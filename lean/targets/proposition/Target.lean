import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Summable

/-- The Laurent monomial with coefficient one at degree `j`. -/
noncomputable def HannaA391810C2.monomial (j : ℤ) : LaurentSeries ℚ :=
  HahnSeries.single j 1

/-- The literal summand, with integer powers in the formal Laurent field. -/
noncomputable def HannaA391810C2.summand (n : ℕ) (j : ℤ) : LaurentSeries ℚ :=
  HannaA391810C2.monomial j * (1 - HannaA391810C2.monomial j) ^ ((n : ℤ) + j)

/-- The coefficient of `x^(-k)` in the original bilateral Laurent sum at zero.
For positive rows the sum has finite support in the summation index at each degree. -/
noncomputable def HannaA391810C2.coefficient (n k : ℕ) : ℚ :=
  ∑ᶠ j : ℤ, (HannaA391810C2.summand n j).coeff (-(k : ℤ))

/-- Paul D. Hanna's OEIS A391810, COMMENT (C.2). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 1 ≤ n → HannaA391810C2.coefficient n 1 = 1
