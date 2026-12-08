import Target
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-
The summand-order and polynomial-evaluation lemmas adapt TrureTuring
contributors' HannaLaurentRowSums.lean (Apache-2.0) at revision
319003fd4fb142c40fd66dcc33ac1295944461b1.
-/
open HahnSeries
open HannaA391810C2 (monomial summand)

private theorem z_ne_zero (k : ℤ) : monomial k ≠ 0 := single_ne_zero (by norm_num)

private theorem order_inv (f : LaurentSeries ℚ) (hf : f ≠ 0) :
    f⁻¹.order = -f.order := by
  have h := order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, order_one] at h
  omega

private theorem order_zpow (f : LaurentSeries ℚ) (hf : f ≠ 0) (a : ℤ) :
    (f ^ a).order = a * f.order := by
  cases a with
  | ofNat a => simp [zpow_natCast, order_pow]
  | negSucc a =>
    rw [zpow_negSucc, order_inv _ (pow_ne_zero _ hf), order_pow]
    simp [Int.negSucc_eq]
    ring

private theorem binomial_order (k : ℤ) (hk : k ≠ 0) :
    (1 - monomial k).order = min 0 k := by
  have htop : (1 - monomial k).orderTop = (min 0 k : ℤ) := by
    rcases lt_or_gt_of_ne hk with h | h
    · rw [sub_eq_add_neg, orderTop_add_eq_right]
      · simp [monomial, orderTop_neg, orderTop_single, min_eq_right h.le]
      · simp only [orderTop_one, orderTop_neg, monomial, orderTop_single (by norm_num : (1 : ℚ) ≠ 0)]
        exact_mod_cast h
    · rw [orderTop_sub]
      · simp [min_eq_left h.le]
      · simp only [orderTop_one, monomial, orderTop_single (by norm_num : (1 : ℚ) ≠ 0)]
        exact_mod_cast h
  have hne : 1 - monomial k ≠ 0 := by
    intro he
    rw [he, orderTop_zero] at htop
    exact WithTop.top_ne_coe htop
  exact WithTop.coe_inj.mp ((order_eq_orderTop_of_ne_zero hne).trans htop)

private theorem binomial_ne_zero (k : ℤ) (hk : k ≠ 0) : 1 - monomial k ≠ 0 := by
  intro h
  have hc := congrArg (fun f : LaurentSeries ℚ => f.coeff k) h
  simp [monomial, hk, coeff_one] at hc

/-- The exact order of every nonzero-index rational summand. -/
private theorem summand_order (n : ℕ) (k : ℤ) (hk : k ≠ 0) :
    (summand n k).order = k + ((n : ℤ) + k) * min 0 k := by
  rw [summand, order_mul (z_ne_zero k) (zpow_ne_zero _ (binomial_ne_zero k hk)),
    order_zpow _ (binomial_ne_zero k hk), binomial_order k hk]
  simp [monomial, order_single]

private theorem summand_zero (n : ℕ) (hn : 0 < n) : summand n 0 = 0 := by
  simp [summand, monomial, zpow_natCast, hn.ne']

private theorem coeff_polynomial (p : Polynomial ℤ) (m : ℕ) :
    (p.eval₂ (Int.castRingHom (LaurentSeries ℚ)) (monomial (-1))).coeff (-(m : ℤ)) =
      (p.coeff m : ℚ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, coeff_add, hp, hq]
  | monomial j a =>
    simp [Polynomial.eval₂_monomial, monomial, single_pow,
      ← single_zero_intCast, single_mul_single, coeff_single, Polynomial.coeff_monomial,
      eq_comm]

private theorem negative_summand_coeff (n h : ℕ) (hh : h ≤ n) :
    (summand n (-(h : ℤ))).coeff (-1) =
      (((Polynomial.X ^ h * (1 - Polynomial.X ^ h) ^ (n - h) :
        Polynomial ℤ).coeff 1 : ℤ) : ℚ) := by
  have hz : monomial (-1) ^ h = monomial (-(h : ℤ)) := by
    simp [monomial, single_pow]
  have he :
      summand n (-(h : ℤ)) =
        (Polynomial.X ^ h * (1 - Polynomial.X ^ h) ^ (n - h) : Polynomial ℤ).eval₂
          (Int.castRingHom (LaurentSeries ℚ)) (monomial (-1)) := by
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_sub, Polynomial.eval₂_one, hz]
    rw [summand, show (n : ℤ) + -(h : ℤ) = ((n - h : ℕ) : ℤ) by omega, zpow_natCast]
  rw [he]
  exact coeff_polynomial _ 1

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  unfold HannaA391810C2.coefficient
  norm_num only [Nat.cast_one]
  rw [finsum_eq_single _ (-1)]
  · change (summand n (-(↑(1 : ℕ) : ℤ))).coeff (-1) = 1
    rw [negative_summand_coeff n 1 hn]
    rw [pow_one, Polynomial.coeff_X_mul]
    change (↑(Polynomial.constantCoeff ((1 - Polynomial.X : Polynomial ℤ) ^ (n - 1))) : ℚ) = 1
    rw [map_pow, map_sub, map_one]
    simp [Polynomial.constantCoeff_apply]
  · intro j hj
    by_cases hj0 : j = 0
    · subst j
      simp [summand_zero n hn]
    rcases lt_or_gt_of_ne hj0 with hjneg | hjpos
    · let h := (-j).toNat
      have he : j = -(h : ℤ) := by omega
      by_cases hle : h ≤ n
      · have hgt : ¬ h ≤ 1 := by omega
        rw [he, negative_summand_coeff n h hle, Polynomial.coeff_X_pow_mul']
        simp [hgt]
      · apply coeff_eq_zero_of_lt_order
        rw [summand_order n j hj0, min_eq_right hjneg.le]
        have hnle : (n : ℤ) + j ≤ -1 := by omega
        have hp : 0 ≤ ((n : ℤ) + j + 1) * j :=
          mul_nonneg_of_nonpos_of_nonpos (by omega) hjneg.le
        calc
          (-1 : ℤ) < 0 := by decide
          _ ≤ j + ((n : ℤ) + j) * j := by simpa [add_mul, add_comm] using hp
    · apply coeff_eq_zero_of_lt_order
      rw [summand_order n j hj0, min_eq_left hjpos.le]
      simp
      omega
