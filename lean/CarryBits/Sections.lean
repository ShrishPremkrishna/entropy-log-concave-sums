import CarryBits.Sign

/-!
# Sections of polynomials and their values at negative numbers
-/

open Finset Polynomial

namespace CarryBits

/-- The `j`-th `r`-section: `F = ∑ j < r, X ^ j * (sec r F j)(X ^ r)`. -/
noncomputable def sec (r : ℕ) (F : ℝ[X]) (j : ℕ) : ℝ[X] :=
  ∑ k ∈ range (F.natDegree + 1), monomial k (F.coeff (r * k + j))

theorem coeff_sec {r : ℕ} (hr : 0 < r) (F : ℝ[X]) (j k : ℕ) :
    (sec r F j).coeff k = F.coeff (r * k + j) := by
  rw [sec, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [sum_ite_eq' (range (F.natDegree + 1)) k]
  split_ifs with h
  · rfl
  · refine (coeff_eq_zero_of_natDegree_lt ?_).symm
    have h1 : F.natDegree < k := by simpa [Nat.lt_succ_iff] using h
    nlinarith

/-- The weight of `X ^ m` in the evaluated section `j`, as a function of `d = m - j`. -/
noncomputable def chi (r : ℕ) (s : ℝ) (d : ℤ) : ℝ :=
  if (r : ℤ) ∣ d then (-s) ^ (d / r) else 0

theorem chi_add {r : ℕ} (hr : 0 < r) {s : ℝ} (hs : 0 < s) (d : ℤ) :
    chi r s (d + r) = -s * chi r s d := by
  have hr' : (r : ℤ) ≠ 0 := by omega
  unfold chi
  by_cases h : (r : ℤ) ∣ d
  · rw [ite_eq_left h, ite_eq_left (dvd_add_self_right.2 h), Int.add_ediv_of_dvd_left h,
      Int.ediv_self hr', zpow_add_one₀ (by linarith), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (by rwa [dvd_add_self_right]), mul_zero]

/-- The section `j` of `F` at `-s`, extended to all integers `j`. -/
noncomputable def val (r : ℕ) (s : ℝ) (j : ℤ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun m => (chi r s (m - j)) • LinearMap.id

theorem val_monomial (r : ℕ) (s : ℝ) (j : ℤ) (m : ℕ) (c : ℝ) :
    val r s j (monomial m c) = chi r s (m - j) * c := by
  rw [val, lsum_apply, sum_monomial_index _ _ (by simp)]
  simp

theorem val_sub {r : ℕ} (hr : 0 < r) {s : ℝ} (hs : 0 < s) (F : ℝ[X]) (j : ℤ) :
    val r s (j - r) F = -s * val r s j F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add]
  | monomial m c =>
    rw [val_monomial, val_monomial, show (m : ℤ) - (j - r) = m - j + r by ring, chi_add hr hs,
      mul_assoc]

theorem val_X_pow_mul (r : ℕ) (s : ℝ) (j : ℤ) (k : ℕ) (F : ℝ[X]) :
    val r s j (X ^ k * F) = val r s (j - k) F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial m c =>
    rw [X_pow_mul_monomial, val_monomial, val_monomial]
    congr 2; push_cast; ring

/-- Multiplication by `p` is a convolution of the evaluated sections. -/
theorem val_mul {r : ℕ} (s : ℝ) (j : ℤ) {p : ℝ[X]} (hp : p.natDegree ≤ r) (F : ℝ[X]) :
    val r s j (p * F) = conv r p.coeff (fun i => val r s i F) j := by
  conv_lhs => rw [as_sum_range' p (r + 1) (by omega), sum_mul, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← smul_eq_C_mul, map_smul, val_X_pow_mul,
    smul_eq_mul]

theorem val_eq_eval {r : ℕ} (hr : 0 < r) (s : ℝ) {j : ℕ} (hj : j < r) (F : ℝ[X]) :
    val r s j F = (sec r F j).eval (-s) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← eval_add]
    congr 1
    ext k
    simp only [coeff_add, coeff_sec hr]
  | monomial m c =>
    rw [val_monomial]
    by_cases h : (r : ℤ) ∣ (m : ℤ) - j
    · obtain ⟨d, hd⟩ := h
      have hr' : (0 : ℤ) < r := by omega
      have hd0 : 0 ≤ d := by
        by_contra hc
        have : (r : ℤ) * d ≤ r * (-1) := mul_le_mul_of_nonneg_left (by omega) hr'.le
        omega
      obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
      have hm : m = r * d + j := by
        have : (m : ℤ) = r * d + j := by linarith
        exact_mod_cast this
      have : sec r (monomial m c) j = monomial d c := by
        ext k
        rw [coeff_sec hr, coeff_monomial_apply, coeff_monomial_apply]
        refine if_congr ?_ rfl rfl
        rw [hm, Nat.add_right_cancel_iff, Nat.mul_right_inj hr.ne']
      rw [this, eval_monomial, chi, hd, ite_eq_left (dvd_mul_right _ _),
        Int.mul_ediv_cancel_left _ hr'.ne', zpow_natCast, mul_comm]
    · have : sec r (monomial m c) j = 0 := by
        ext k
        rw [coeff_sec hr, coeff_monomial_apply, ite_eq_right, coeff_zero]
        rintro rfl
        exact h ⟨k, by push_cast; ring⟩
      rw [this, chi, ite_eq_right h, eval_zero, zero_mul]

/-- A factor `α + β X ^ r` multiplies every section by `α + β X`. -/
theorem sec_endpoint {r : ℕ} (hr : 0 < r) (α β : ℝ) (F : ℝ[X]) {j : ℕ} (hj : j < r) :
    sec r ((C α + C β * X ^ r) * F) j = (C α + C β * X) * sec r F j := by
  ext k
  rw [coeff_sec hr, add_mul, add_mul, coeff_add, coeff_add, mul_assoc, mul_assoc]
  simp only [coeff_C_mul, coeff_sec hr, coeff_X_pow_mul']
  rcases k with _ | k
  · simp [hj]
  · rw [ite_eq_left (by nlinarith), coeff_X_mul, coeff_sec hr]
    congr 3
    rw [mul_add]; omega

/-- All coefficients up to degree `m * r` are positive, and there are no others. -/
def PosCoeff (r m : ℕ) (F : ℝ[X]) : Prop :=
  F.natDegree ≤ m * r ∧ ∀ i ≤ m * r, 0 < F.coeff i

theorem PosCoeff.mul {r m : ℕ} {p F : ℝ[X]} (hp : PosCoeff r 1 p) (hF : PosCoeff r m F) :
    PosCoeff r (m + 1) (p * F) := by
  have nn : ∀ {l} {G : ℝ[X]}, PosCoeff r l G → ∀ i, 0 ≤ G.coeff i := fun {l G} hG i => by
    rcases Nat.lt_or_ge (l * r) i with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (hG.1.trans_lt h)]
    · exact (hG.2 i h).le
  refine ⟨natDegree_mul_le.trans ((Nat.add_le_add hp.1 hF.1).trans (by ring_nf; rfl)),
    fun i hi => ?_⟩
  rw [coeff_mul]
  refine sum_pos' (fun x _ => mul_nonneg (nn hp _) (nn hF _)) ⟨(min i r, i - min i r), ?_, ?_⟩
  · simp
  · refine mul_pos (hp.2 _ (by simp)) (hF.2 _ ?_)
    rw [add_mul, one_mul] at hi
    simp only
    omega

theorem PosCoeff.sec_zero {r m : ℕ} (hr : 0 < r) {F : ℝ[X]} (hF : PosCoeff r m F) :
    (sec r F 0).natDegree ≤ m ∧ ∀ k ≤ m, 0 < (sec r F 0).coeff k := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k hk => ?_⟩
  · rw [coeff_sec hr]
    exact coeff_eq_zero_of_natDegree_lt (hF.1.trans_lt (by nlinarith))
  · rw [coeff_sec hr]
    exact hF.2 _ (by nlinarith)

theorem PosCoeff.sec_pos {r m : ℕ} {F : ℝ[X]} (hF : PosCoeff r (m + 1) F) {j : ℕ}
    (hj : 0 < j) (hjr : j < r) :
    (sec r F j).natDegree ≤ m ∧ ∀ k ≤ m, 0 < (sec r F j).coeff k := by
  have hr : 0 < r := by omega
  refine ⟨natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k hk => ?_⟩
  · rw [coeff_sec hr]
    exact coeff_eq_zero_of_natDegree_lt (hF.1.trans_lt (by nlinarith))
  · rw [coeff_sec hr]
    exact hF.2 _ (by nlinarith)

end CarryBits
