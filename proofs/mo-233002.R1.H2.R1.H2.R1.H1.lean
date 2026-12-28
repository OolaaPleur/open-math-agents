import OMAReductions.R_mo_233002_R1_H2_R1_H2_R1
import Mathlib

-- Step mo-233002.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-233002.R1.H2.R1.H2.R1
-- Credit: @OolaaPleur
-- Proof: the normalized translates of f lie in a compact product of finite sets; take a minimal
-- nonempty closed shift-invariant subset of their orbit closure (Zorn plus Cantor intersection) and
-- a point h of it. h is approximated by translates of f, and it is uniformly recurrent by a finite
-- subcover of the minimal set.

open Set Topology

namespace OMAH1

section
variable {A B : Type} [Group A] [Group B]

/-- The normalized right shift of a function `A → B`. -/
def shift (k : A) (φ : A → B) : A → B := fun x => (φ k)⁻¹ * φ (k * x)

lemma shift_shift (j k : A) (φ : A → B) : shift j (shift k φ) = shift (k * j) φ := by
  funext x
  simp only [shift, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

variable [TopologicalSpace B] [DiscreteTopology B]

lemma continuous_shift (k : A) : Continuous (shift k : (A → B) → A → B) :=
  continuous_pi fun x => by
    have h1 : Continuous fun p : B × B => p.1⁻¹ * p.2 := continuous_of_discreteTopology
    have h2 : Continuous fun a : A → B => (a k, a (k * x)) :=
      (continuous_apply k).prodMk (continuous_apply (k * x))
    exact h1.comp h2

lemma isOpen_cyl {P : Set A} (hP : P.Finite) (h : A → B) :
    IsOpen {φ : A → B | ∀ x ∈ P, φ x = h x} := by
  have : {φ : A → B | ∀ x ∈ P, φ x = h x} = ⋂ x ∈ P, (fun φ : A → B => φ x) ⁻¹' {h x} := by
    ext φ; simp
  rw [this]
  exact hP.isOpen_biInter fun x _ => (isOpen_discrete {h x}).preimage (continuous_apply x)

lemma closure_orbit_invariant (φ : A → B) (k : A) :
    MapsTo (shift k) (closure (range fun g => shift g φ)) (closure (range fun g => shift g φ)) := by
  intro ψ hψ
  refine closure_mono ?_ (image_closure_subset_closure_image (continuous_shift k) ⟨ψ, hψ, rfl⟩)
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨g * k, (shift_shift k g φ).symm⟩

end

theorem solution_aux : OMA.R_mo_233002_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_mo_233002_R1_H2_R1_H2_R1.H1
  intro A B _ _ f hfin
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  set F : A → Set B := fun s => range fun x => (f x)⁻¹ * f (x * s) with hF
  set S : Set (A → B) := Set.pi univ F with hS
  have hSc : IsCompact S := isCompact_univ_pi fun x => (hfin x).isCompact
  set X : Set (A → B) := closure (range fun g => shift g f) with hX
  have hXS : X ⊆ S := by
    refine closure_minimal ?_ hSc.isClosed
    rintro _ ⟨g, rfl⟩ x -
    exact ⟨g, rfl⟩
  have hXc : IsCompact X := hSc.of_isClosed_subset isClosed_closure hXS
  have hfX : shift 1 f ∈ X := subset_closure ⟨1, rfl⟩
  -- the family of nonempty closed invariant subsets of `X`
  let 𝒞 : Set (Set (A → B)) :=
    {M | M ⊆ X ∧ M.Nonempty ∧ IsClosed M ∧ ∀ k, MapsTo (shift k) M M}
  have hX𝒞 : X ∈ 𝒞 := ⟨subset_rfl, ⟨shift 1 f, hfX⟩, isClosed_closure, closure_orbit_invariant f⟩
  obtain ⟨M, hM, hMmin⟩ := zorn_superset 𝒞 (by
    intro c hc hch
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨X, hX𝒞, by simp⟩
    have : Nonempty c := hne.to_subtype
    refine ⟨⋂₀ c, ⟨?_, ?_, ?_, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
    · obtain ⟨s, hs⟩ := hne
      exact (sInter_subset_of_mem hs).trans (hc hs).1
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (fun a ha b hb => (hch.total ha hb).elim (fun hab => ⟨a, ha, subset_rfl, hab⟩)
          (fun hba => ⟨b, hb, hba, subset_rfl⟩)) (fun U hU => (hc hU).2.1)
        (fun U hU => hXc.of_isClosed_subset (hc hU).2.2.1 (hc hU).1)
        (fun U hU => (hc hU).2.2.1)
    · exact isClosed_sInter fun U hU => (hc hU).2.2.1
    · intro k φ hφ
      exact mem_sInter.mpr fun U hU => (hc hU).2.2.2 k (mem_sInter.mp hφ U hU))
  obtain ⟨hMX, ⟨h, hhM⟩, hMcl, hMinv⟩ := hM
  -- every orbit closure inside `M` is `M`
  have horb : ∀ φ ∈ M, h ∈ closure (range fun k => shift k φ) := by
    intro φ hφ
    have hsub : closure (range fun k => shift k φ) ⊆ M :=
      closure_minimal (by rintro _ ⟨k, rfl⟩; exact hMinv k hφ) hMcl
    have hY : closure (range fun k => shift k φ) ∈ 𝒞 :=
      ⟨hsub.trans hMX, ⟨shift 1 φ, subset_closure ⟨1, rfl⟩⟩, isClosed_closure,
        closure_orbit_invariant φ⟩
    exact hMmin hY hsub hhM
  refine ⟨h, ?_, ?_⟩
  · intro P hP
    obtain ⟨_, hU, ⟨g, rfl⟩⟩ :=
      mem_closure_iff.mp (hMX hhM) _ (isOpen_cyl hP h) (fun x _ => rfl)
    exact ⟨g, fun x hx => (hU x hx).symm⟩
  · intro P hP
    have hMc : IsCompact M := hXc.of_isClosed_subset hMcl hMX
    obtain ⟨t, ht⟩ := hMc.elim_finite_subcover
      (fun k : A => shift k ⁻¹' {φ : A → B | ∀ x ∈ P, φ x = h x})
      (fun k => (isOpen_cyl hP h).preimage (continuous_shift k)) (by
        intro φ hφ
        obtain ⟨_, hU, ⟨k, rfl⟩⟩ :=
          mem_closure_iff.mp (horb φ hφ) _ (isOpen_cyl hP h) (fun x _ => rfl)
        exact mem_iUnion.mpr ⟨k, hU⟩)
    refine ⟨(t : Set A), t.finite_toSet, fun g => ?_⟩
    obtain ⟨k, hk, hkU⟩ := mem_iUnion₂.mp (ht (hMinv g hhM))
    refine ⟨k, hk, fun x hx => ?_⟩
    have := hkU x hx
    rw [shift_shift] at this
    exact this.symm

end OMAH1

theorem OMA.solution : OMA.R_mo_233002_R1_H2_R1_H2_R1.H1 := by
  exact OMAH1.solution_aux
