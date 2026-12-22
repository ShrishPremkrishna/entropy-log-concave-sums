import CarryBits.Limit

/-!
# The extremal polynomial, and recovering its factors
-/

open Finset Polynomial

namespace CarryBits

/-- The generating polynomial of a fair draw from `{0, r}`. -/
noncomputable def fair (r : ℕ) : ℝ[X] := C (1 / 2) + C (1 / 2) * X ^ r

/-- The generating polynomial of the law with mass `a / 2` on `0` and on `r`, and mass `b`
on each interior point. -/
noncomputable def core (r : ℕ) (a b : ℝ) : ℝ[X] :=
  ofCoeff r fun k => if k = 0 ∨ k = r then a / 2 else b

theorem coeff_fair {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (fair r).coeff k = if k = 0 ∨ k = r then 1 / 2 else 0 := by
  rw [fair, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
  rcases eq_or_ne k 0 with rfl | h0
  · simp [hr.ne]
  · by_cases h : k = r <;> simp [h0, h, hr.ne']

theorem sec_core_zero {r : ℕ} (hr : 2 ≤ r) (a b : ℝ) :
    sec r (core r a b) 0 = C a * bit (1 / 2) := by
  ext k
  rw [coeff_sec (by omega), core, coeff_ofCoeff, coeff_C_mul, bit, coeff_add, coeff_C,
    coeff_C_mul, coeff_X]
  rcases k with _ | _ | k
  · simp; ring
  · simp; ring
  · have : ¬ r * (k + 2) + 0 ≤ r := by nlinarith
    rw [ite_eq_right this]; simp

theorem sec_core_pos {r : ℕ} (a b : ℝ) {j : ℕ} (hj : 0 < j) (hjr : j < r) :
    sec r (core r a b) j = C b := by
  ext k
  rw [coeff_sec (by omega), core, coeff_ofCoeff, coeff_C]
  rcases k with _ | k
  · have h1 : ¬ (r * 0 + j = 0 ∨ r * 0 + j = r) := by omega
    rw [ite_eq_left (by omega), ite_eq_right h1]; simp
  · have : ¬ r * (k + 1) + j ≤ r := by nlinarith
    rw [ite_eq_right this]; simp

theorem bits_half (m : ℕ) : bits (fun _ : Fin m => (1 / 2 : ℝ)) = bit (1 / 2) ^ m := by
  simp [bits]

theorem fair_sec {r : ℕ} (hr : 0 < r) (m : ℕ) (F : ℝ[X]) {j : ℕ} (hj : j < r) :
    sec r (fair r ^ m * F) j = bit (1 / 2) ^ m * sec r F j := by
  have := sec_endpoints hr (range m) (fun _ => 1 / 2) (fun _ => 1 / 2) F hj
  simp only [prod_const, card_range] at this
  rw [fair, this, bit]
  norm_num

/-- The sections of the extremal polynomial. -/
theorem sec_extremal {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (a b : ℝ) {j : ℕ} (hj : j < r) :
    sec r (fair r ^ (n - 1) * core r a b) j =
      C (if j = 0 then a else b) * bit (1 / 2) ^ (if j = 0 then n else n - 1) := by
  rw [fair_sec (by omega) _ _ hj]
  split_ifs with h
  · subst h
    rw [sec_core_zero hr, mul_left_comm, ← pow_succ, Nat.sub_add_cancel hn]
  · rw [sec_core_pos a b (by omega) hj, mul_comm]

theorem eq_of_sec {r : ℕ} (hr : 0 < r) {F G : ℝ[X]} (h : ∀ j < r, sec r F j = sec r G j) :
    F = G := by
  ext m
  have := congrArg (fun Q : ℝ[X] => Q.coeff (m / r)) (h (m % r) (Nat.mod_lt _ hr))
  simpa only [coeff_sec hr, Nat.div_add_mod] using this

/-! ### Evaluation at `exp (π i / r)` -/

/-- The point where only fair endpoint factors vanish. -/
noncomputable def zeta (r : ℕ) : ℂ := Complex.exp ((Real.pi / r : ℝ) * Complex.I)

theorem zeta_pow (r k : ℕ) : zeta r ^ k =
    (Real.cos (k * (Real.pi / r)) : ℂ) + Real.sin (k * (Real.pi / r)) * Complex.I := by
  rw [zeta, ← Complex.exp_natCast_mul, ← mul_assoc, Complex.exp_mul_I]
  push_cast
  rfl

theorem zeta_pow_self {r : ℕ} (hr : 0 < r) : zeta r ^ r = -1 := by
  have : (r : ℝ) * (Real.pi / r) = Real.pi := by field_simp
  rw [zeta_pow, this]; simp

theorem aeval_fair {r : ℕ} (hr : 0 < r) : aeval (zeta r) (fair r) = 0 := by
  rw [fair, map_add, map_mul, map_pow, aeval_C, aeval_X, zeta_pow_self hr]; simp

/-- A law whose generating polynomial vanishes at `zeta r` is fair on `{0, r}`. -/
theorem eq_fair {r : ℕ} (hr : 0 < r) {p : ℝ[X]} (hd : p.natDegree ≤ r) (hp : ∀ k, 0 ≤ p.coeff k)
    (h1 : p.eval 1 = 1) (hz : aeval (zeta r) p = 0) : p = fair r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd)] at hz
  simp only [zeta_pow] at hz
  have him := congrArg Complex.im hz
  have hre := congrArg Complex.re hz
  simp only [Complex.im_sum, Complex.re_sum, Complex.real_smul, Complex.mul_im, Complex.mul_re,
    Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, Complex.zero_im, Complex.zero_re, mul_zero, mul_one, zero_mul, add_zero,
    zero_add, sub_zero] at him hre
  have hsin : ∀ k ≤ r, 0 ≤ Real.sin (k * (Real.pi / r)) := fun k hk => by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    have : (k : ℝ) ≤ r := by exact_mod_cast hk
    calc (k : ℝ) * (Real.pi / r) ≤ r * (Real.pi / r) := by gcongr
      _ = Real.pi := by field_simp
  have hint : ∀ k, 0 < k → k < r → p.coeff k = 0 := fun k h0 hk => by
    have h2 := (sum_eq_zero_iff_of_nonneg fun k hk => mul_nonneg (hp k)
      (hsin k (by simpa [Nat.lt_succ_iff] using hk))).1 him k (by simp; omega)
    refine (mul_eq_zero.1 h2).resolve_right (ne_of_gt ?_)
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have : (k : ℝ) < r := by exact_mod_cast hk
    calc (k : ℝ) * (Real.pi / r) < r * (Real.pi / r) := by gcongr
      _ = Real.pi := by field_simp
  have ends : ∀ f : ℕ → ℝ, (∀ k, 0 < k → k < r → f k = 0) →
      ∑ k ∈ range (r + 1), f k = f 0 + f r := fun f hf => by
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ', sum_eq_zero fun k hk => hf (k + 1) (by omega)
      (by have := mem_range.1 hk; omega)]
    ring
  rw [ends _ fun k h0 hk => by rw [hint k h0 hk, zero_mul]] at hre
  have hpi : (r : ℝ) * (Real.pi / r) = Real.pi := by field_simp
  rw [hpi] at hre
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Real.cos_pi] at hre
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)] at h1
  simp only [one_pow, mul_one] at h1
  rw [ends _ hint] at h1
  ext k
  rw [coeff_fair hr]
  rcases Nat.lt_or_ge r k with h | h
  · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rcases eq_or_ne k 0 with rfl | h0
    · simp; linarith
    · rcases eq_or_ne k r with rfl | h2
      · simp; linarith
      · rw [ite_eq_right (by omega), hint k (by omega) (by omega)]

theorem fair_ne_zero {r : ℕ} (hr : 0 < r) : fair r ≠ 0 := fun h => by
  have := coeff_fair hr 0
  rw [h] at this
  simp at this

/-- All but one of the factors of the extremal polynomial are fair endpoint laws. -/
theorem factors_eq {n r : ℕ} (hr : 0 < r) (hn : 1 ≤ n) {P : Fin n → ℝ[X]}
    (hd : ∀ i, (P i).natDegree ≤ r) (hp : ∀ i k, 0 ≤ (P i).coeff k) (h1 : ∀ i, (P i).eval 1 = 1)
    {q : ℝ[X]} (h : ∏ i, P i = fair r ^ (n - 1) * q) :
    ∃ a, (∀ i ≠ a, P i = fair r) ∧ P a = q := by
  classical
  set V : Finset (Fin n) := univ.filter fun i => P i = fair r with hV
  have hsplit : (∏ i ∈ univ \ V, P i) * fair r ^ V.card = fair r ^ (n - 1) * q := by
    rw [← h, ← prod_sdiff (subset_univ V)]
    congr 1
    rw [← prod_const]
    exact prod_congr rfl fun i hi => (mem_filter.1 hi).2.symm
  have hVn : V.card ≤ n := by simpa using card_le_univ V
  have hVc : n - 1 ≤ V.card := by
    by_contra hc
    have e : fair r ^ (n - 1) = fair r ^ (n - 1 - V.card - 1) * fair r * fair r ^ V.card := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    have e2 : ∏ i ∈ univ \ V, P i = fair r ^ (n - 1 - V.card - 1) * fair r * q := by
      refine mul_right_cancel₀ (pow_ne_zero V.card (fair_ne_zero hr)) ?_
      rw [hsplit, e]; ring
    have e3 := congrArg (aeval (zeta r)) e2
    rw [map_mul, map_mul, aeval_fair hr, mul_zero, zero_mul, map_prod] at e3
    obtain ⟨i, hi, hi0⟩ := prod_eq_zero_iff.1 e3
    have := eq_fair hr (hd i) (hp i) (h1 i) hi0
    simp only [hV, Finset.mem_sdiff, mem_univ, mem_filter, true_and] at hi
    exact hi this
  have hex : ∃ a, ∀ i ≠ a, i ∈ V := by
    have hc : (univ \ V).card ≤ 1 := by
      have := card_sdiff_add_card_eq_card (subset_univ V)
      simp only [card_univ, Fintype.card_fin] at this
      omega
    rcases Nat.eq_zero_or_pos (univ \ V).card with h0 | h0
    · refine ⟨⟨0, hn⟩, fun i _ => ?_⟩
      by_contra hi
      have : i ∈ univ \ V := by simp [hi]
      rw [card_eq_zero.1 h0] at this
      simp at this
    · obtain ⟨a, ha⟩ := card_eq_one.1 (le_antisymm hc h0)
      refine ⟨a, fun i hi => ?_⟩
      by_contra hiV
      have : i ∈ univ \ V := by simp [hiV]
      rw [ha, mem_singleton] at this
      exact hi this
  obtain ⟨a, ha⟩ := hex
  have hfair : ∀ i ≠ a, P i = fair r := fun i hi => (mem_filter.1 (ha i hi)).2
  refine ⟨a, hfair, ?_⟩
  rw [← mul_prod_erase univ P (mem_univ a), prod_congr rfl fun i hi => hfair i (ne_of_mem_erase hi),
    prod_const, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, mul_comm] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (fair_ne_zero hr)) h

end CarryBits
