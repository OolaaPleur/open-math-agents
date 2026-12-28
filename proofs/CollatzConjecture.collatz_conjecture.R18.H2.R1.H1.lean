import OMAReductions.R_CollatzConjecture_collatz_conjecture_R18_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R18.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R18.H2.R1
-- Credit: @SultanovIlnur
-- Finite check: the 18 values n ≤ 302 with n % 32 ∈ {27, 31}; each drops below its start after an explicit
-- number of Collatz steps, checked by the kernel.

open CollatzConjecture

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R18_H2_R1.H1 := by
  intro n h1 h2 h3
  interval_cases n <;> first
    | omega
    | exact ⟨13, by decide +kernel⟩
    | exact ⟨11, by decide +kernel⟩
    | exact ⟨21, by decide +kernel⟩
    | exact ⟨96, by decide +kernel⟩
    | exact ⟨91, by decide +kernel⟩
    | exact ⟨88, by decide +kernel⟩
    | exact ⟨73, by decide +kernel⟩
    | exact ⟨24, by decide +kernel⟩
    | exact ⟨65, by decide +kernel⟩
    | exact ⟨34, by decide +kernel⟩
    | exact ⟨50, by decide +kernel⟩
    | exact ⟨44, by decide +kernel⟩
    | exact ⟨39, by decide +kernel⟩
    | exact ⟨16, by decide +kernel⟩
