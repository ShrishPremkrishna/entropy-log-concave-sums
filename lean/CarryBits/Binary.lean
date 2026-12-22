import CarryBits.Bits

/-!
# The binary theorem of Shepp–Olkin and Mateev, with its equality case

A maximizer of the entropy over all parameters exists by compactness. It has parameters in
`(0,1)`, all of them equal, and then a derivative and a thinning argument show that the
common value is `1/2`.
-/

open Finset Polynomial Real

namespace CarryBits

/-- The entropy of the sum of bits with parameters `q`. -/
noncomputable def Hb {m : ℕ} (q : Fin m → ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), negMulLog ((bits q).coeff k)

/-! ### Coefficients -/

theorem coeff_bit_mul_zero (t : ℝ) (Q : ℝ[X]) : (bit t * Q).coeff 0 = (1 - t) * Q.coeff 0 := by
  simp [bit, mul_coeff_zero]

theorem coeff_bit_mul_succ (t : ℝ) (Q : ℝ[X]) (k : ℕ) :
    (bit t * Q).coeff (k + 1) = (1 - t) * Q.coeff (k + 1) + t * Q.coeff k := by
  rw [bit, add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul]

theorem coeff_bit_mul (t : ℝ) (Q : ℝ[X]) (k : ℕ) :
    (bit t * Q).coeff k = Q.coeff k + t * ((X * Q).coeff k - Q.coeff k) := by
  rcases k with _ | k
  · rw [coeff_bit_mul_zero]; simp; ring
  · rw [coeff_bit_mul_succ, coeff_X_mul]; ring

/-- Positive coefficients up to degree `n`, none beyond, and log-concavity. -/
structure Nice (n : ℕ) (Q : ℝ[X]) : Prop where
  deg : Q.natDegree ≤ n
  pos : ∀ k ≤ n, 0 < Q.coeff k
  lc : ∀ k, Q.coeff k * Q.coeff (k + 2) ≤ Q.coeff (k + 1) ^ 2

theorem Nice.nonneg {n : ℕ} {Q : ℝ[X]} (h : Nice n Q) (k : ℕ) : 0 ≤ Q.coeff k := by
  rcases Nat.lt_or_ge n k with hk | hk
  · rw [coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt hk)]
  · exact (h.pos k hk).le

theorem Nice.lc' {n : ℕ} {Q : ℝ[X]} (h : Nice n Q) (k : ℕ) :
    Q.coeff k * Q.coeff (k + 3) ≤ Q.coeff (k + 1) * Q.coeff (k + 2) := by
  rcases Nat.lt_or_ge n (k + 3) with hk | hk
  · rw [coeff_eq_zero_of_natDegree_lt (h.deg.trans_lt hk), mul_zero]
    exact mul_nonneg (h.nonneg _) (h.nonneg _)
  · have h1 := h.pos (k + 1) (by omega)
    have h2 := h.pos (k + 2) (by omega)
    refine le_of_mul_le_mul_right ?_ (mul_pos h1 h2)
    calc Q.coeff k * Q.coeff (k + 3) * (Q.coeff (k + 1) * Q.coeff (k + 2))
        = (Q.coeff k * Q.coeff (k + 2)) * (Q.coeff (k + 1) * Q.coeff (k + 1 + 2)) := by ring
      _ ≤ Q.coeff (k + 1) ^ 2 * Q.coeff (k + 1 + 1) ^ 2 :=
          mul_le_mul (h.lc k) (h.lc (k + 1)) (mul_nonneg (h.nonneg _) (h.nonneg _)) (sq_nonneg _)
      _ = _ := by ring

theorem Nice.bit_mul {n : ℕ} {Q : ℝ[X]} (h : Nice n Q) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Nice (n + 1) (bit t * Q) := by
  have hu : 0 < 1 - t := by linarith
  refine ⟨?_, fun k hk => ?_, fun k => ?_⟩
  · refine natDegree_mul_le.trans ?_
    have := natDegree_bit_le t
    have := h.deg
    omega
  · rcases k with _ | k
    · rw [coeff_bit_mul_zero]; exact mul_pos hu (h.pos 0 (by omega))
    · rw [coeff_bit_mul_succ]
      have := mul_pos h0 (h.pos k (by omega))
      have := mul_nonneg hu.le (h.nonneg (k + 1))
      linarith
  · rcases k with _ | k
    · rw [coeff_bit_mul_zero, coeff_bit_mul_succ, coeff_bit_mul_succ]
      have a := mul_le_mul_of_nonneg_left (h.lc 0) (mul_nonneg hu.le hu.le)
      have b := mul_nonneg (mul_nonneg hu.le h0.le) (mul_nonneg (h.nonneg 0) (h.nonneg 1))
      have c := sq_nonneg (t * Q.coeff 0)
      simp only [zero_add] at a b c ⊢
      nlinarith
    · rw [coeff_bit_mul_succ, coeff_bit_mul_succ, coeff_bit_mul_succ]
      have a := mul_le_mul_of_nonneg_left (h.lc (k + 1)) (mul_nonneg hu.le hu.le)
      have b := mul_le_mul_of_nonneg_left (h.lc' k) (mul_nonneg hu.le h0.le)
      have c := mul_le_mul_of_nonneg_left (h.lc k) (mul_nonneg h0.le h0.le)
      simp only [add_assoc, Nat.reduceAdd] at a b c ⊢
      nlinarith

theorem nice_prod {ι : Type*} (s : Finset ι) {q : ι → ℝ} (hq : ∀ i, 0 < q i ∧ q i < 1) :
    Nice s.card (∏ i ∈ s, bit (q i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k hk => ?_, fun k => ?_⟩
    · obtain rfl : k = 0 := by simpa using hk
      simp
    · simp only [prod_empty]
      rw [coeff_one, coeff_one, ite_eq_right (by omega : ¬ k + 2 = 0), mul_zero]
      positivity
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    exact ih.bit_mul (hq a).1 (hq a).2

theorem sum_coeff_of_eval {Q : ℝ[X]} {n : ℕ} (hd : Q.natDegree ≤ n) :
    ∑ k ∈ range (n + 1), Q.coeff k = Q.eval 1 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]; simp

/-! ### Gibbs' inequality -/

theorem gibbs_term {f g : ℝ} (hf : 0 < f) (hg : 0 < g) :
    negMulLog f ≤ -(f * log g) + (g - f) ∧
      (f ≠ g → negMulLog f < -(f * log g) + (g - f)) := by
  have e : log g = log f + log (g / f) := by
    rw [log_div hg.ne' hf.ne']; ring
  have e2 : f * (g / f - 1) = g - f := by field_simp
  have hdiv : 0 < g / f := div_pos hg hf
  rw [negMulLog, e]
  constructor
  · have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hdiv) hf.le
    linarith
  · intro hne
    have h1 : g / f ≠ 1 := fun h => hne ((div_eq_one_iff_eq hf.ne').1 h).symm
    have := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos hdiv h1) hf
    linarith

theorem gibbs_lt {s : Finset ℕ} {f g : ℕ → ℝ} (hf : ∀ k ∈ s, 0 < f k) (hg : ∀ k ∈ s, 0 < g k)
    (hsum : ∑ k ∈ s, f k = ∑ k ∈ s, g k) {a : ℕ} (ha : a ∈ s) (hne : f a ≠ g a) :
    ∑ k ∈ s, negMulLog (f k) < -∑ k ∈ s, f k * log (g k) := by
  have : ∑ k ∈ s, negMulLog (f k) < ∑ k ∈ s, (-(f k * log (g k)) + (g k - f k)) :=
    sum_lt_sum (fun k hk => (gibbs_term (hf k hk) (hg k hk)).1)
      ⟨a, ha, (gibbs_term (hf a ha) (hg a ha)).2 hne⟩
  rw [sum_add_distrib, sum_sub_distrib, hsum, sub_self, add_zero, sum_neg_distrib] at this
  exact this

/-! ### Expectations under binomial laws -/

/-- The expectation of `g` under the law with generating polynomial `Q`. -/
noncomputable def pair (g : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun k => (g k) • LinearMap.id

theorem pair_monomial (g : ℕ → ℝ) (k : ℕ) (c : ℝ) : pair g (monomial k c) = g k * c := by
  rw [pair, lsum_apply, sum_monomial_index _ _ (by simp)]; simp

theorem pair_eq_sum (g : ℕ → ℝ) {Q : ℝ[X]} {n : ℕ} (hd : Q.natDegree ≤ n) :
    pair g Q = ∑ k ∈ range (n + 1), Q.coeff k * g k := by
  conv_lhs => rw [as_sum_range' Q (n + 1) (by omega), map_sum]
  exact sum_congr rfl fun k _ => by rw [pair_monomial, mul_comm]

theorem pair_bit_mul (g : ℕ → ℝ) (p : ℝ) (Q : ℝ[X]) :
    pair g (bit p * Q) = pair (fun k => (1 - p) * g k + p * g (k + 1)) Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, map_add, hP, hQ]
  | monomial k c =>
    rw [bit, add_mul, mul_assoc, X_mul_monomial, C_mul_monomial, C_mul_monomial, map_add,
      pair_monomial, pair_monomial, pair_monomial]
    ring

theorem pair_lin (a b : ℝ) (g g' : ℕ → ℝ) (Q : ℝ[X]) :
    pair (fun k => a * g k + b * g' k) Q = a * pair g Q + b * pair g' Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]; ring
  | monomial k c => rw [pair_monomial, pair_monomial, pair_monomial]; ring

theorem pair_const (c : ℝ) (Q : ℝ[X]) : pair (fun _ => c) Q = c * Q.eval 1 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, hP, hQ, eval_add]; ring
  | monomial k d => rw [pair_monomial]; simp

theorem pair_pow_lt {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (M : ℕ) {g g' : ℕ → ℝ}
    (h : ∀ k, g k < g' k) : pair g (bit p ^ M) < pair g' (bit p ^ M) := by
  induction M generalizing g g' with
  | zero =>
    rw [pow_zero, ← C_1, ← monomial_zero_left, pair_monomial, pair_monomial]
    simpa using h 0
  | succ M ih =>
    rw [pow_succ', pair_bit_mul, pair_bit_mul]
    refine ih fun k => ?_
    have a := mul_lt_mul_of_pos_left (h k) (show 0 < 1 - p by linarith)
    have b := mul_lt_mul_of_pos_left (h (k + 1)) h0
    linarith

/-- Thinning: keeping each success with probability `t` turns `b` into `t * b`. -/
theorem thinning (t b : ℝ) (M : ℕ) (g : ℕ → ℝ) :
    pair (fun K => pair g (bit t ^ K)) (bit b ^ M) = pair g (bit (t * b) ^ M) := by
  induction M generalizing g with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, ← monomial_zero_left, pair_monomial, pow_zero, ← C_1,
      ← monomial_zero_left, mul_one]
  | succ M ih =>
    rw [pow_succ', pow_succ', pair_bit_mul, pair_bit_mul, ← ih]
    congr 2
    ext K
    rw [pow_succ', pair_bit_mul, ← pair_lin]
    congr 2
    ext k
    ring

theorem coeff_bit_pow {p : ℝ} (hp : p ≠ 0) (M k : ℕ) (hk : k ≤ M) :
    (bit p ^ M).coeff k = M.choose k * p ^ k * (1 - p) ^ (M - k) := by
  have : bit p = C p * (X + C ((1 - p) / p)) := by
    rw [bit, mul_add, ← C_mul, mul_div_cancel₀ _ hp]; ring
  rw [this, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow, div_pow]
  have : p ^ M = p ^ k * p ^ (M - k) := by rw [← pow_add]; congr 1; omega
  rw [this]
  field_simp

theorem natDegree_bit_pow_le (p : ℝ) (M : ℕ) : (bit p ^ M).natDegree ≤ M :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left M (natDegree_bit_le p))

/-- `E 1/(K+1)` for a binomial variable. -/
theorem pair_inv {t : ℝ} (ht : t ≠ 0) (K : ℕ) :
    ((K : ℝ) + 1) * t * pair (fun k => ((k : ℝ) + 1)⁻¹) (bit t ^ K) = 1 - (1 - t) ^ (K + 1) := by
  rw [pair_eq_sum _ (natDegree_bit_pow_le t K), mul_sum]
  have h1 : ∑ k ∈ range (K + 1 + 1), (bit t ^ (K + 1)).coeff k = 1 := by
    rw [sum_coeff_of_eval (natDegree_bit_pow_le t _), eval_pow, eval_one_bit, one_pow]
  rw [sum_range_succ'] at h1
  rw [coeff_bit_pow ht _ 0 (by omega)] at h1
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, tsub_zero] at h1
  have h1' : 1 - (1 - t) ^ (K + 1) =
      ∑ k ∈ range (K + 1), (bit t ^ (K + 1)).coeff (k + 1) := by linarith
  rw [h1']
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ K := by simpa [Nat.lt_succ_iff] using hk
  rw [coeff_bit_pow ht _ k hk, coeff_bit_pow ht _ (k + 1) (by omega),
    show K + 1 - (k + 1) = K - k by omega]
  have h2 : ((K : ℝ) + 1) * K.choose k = (K + 1).choose (k + 1) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq K k
  have h3 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination t * t ^ k * (1 - t) ^ (K - k) * h2

/-- The average of `log (K' + 1)` when `K'` is a thinning of `K`. -/
theorem thin_log {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (K : ℕ) :
    log t + log ((K : ℝ) + 1) < pair (fun k => log ((k : ℝ) + 1)) (bit t ^ K) := by
  have hK : (0 : ℝ) < K + 1 := by positivity
  set c := ((K : ℝ) + 1) * t with hc
  have hc0 : 0 < c := mul_pos hK h0
  have key : ∀ k : ℕ, (log c + 1) * 1 + (-c) * ((k : ℝ) + 1)⁻¹ ≤ log ((k : ℝ) + 1) := fun k => by
    have hk : (0 : ℝ) < k + 1 := by positivity
    have := log_le_sub_one_of_pos (div_pos hc0 hk)
    rw [log_div hc0.ne' hk.ne'] at this
    rw [div_eq_mul_inv] at this
    linarith
  have hle : pair (fun k => (log c + 1) * 1 + (-c) * ((k : ℝ) + 1)⁻¹) (bit t ^ K) ≤
      pair (fun k => log ((k : ℝ) + 1)) (bit t ^ K) := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := pair_pow_lt h0 h1 K (g := fun k => (log c + 1) * 1 + (-c) * ((k : ℝ) + 1)⁻¹)
      (g' := fun k => 1 * log ((k : ℝ) + 1) + 1 * ε) fun k => by
        have := key k
        rw [one_mul, one_mul]
        exact lt_of_le_of_lt this (lt_add_of_pos_right _ hε)
    rw [pair_lin 1 1 (fun k : ℕ => log ((k : ℝ) + 1)) (fun _ => ε), pair_const] at this
    exact lt_of_lt_of_eq this (by simp [eval_pow])
  rw [pair_lin (log c + 1) (-c) (fun _ => 1) (fun k : ℕ => ((k : ℝ) + 1)⁻¹), pair_const] at hle
  have h2 := pair_inv h0.ne' K
  rw [← hc] at h2
  have h3 : 0 < (1 - t) ^ (K + 1) := pow_pos (by linarith) _
  rw [eval_pow, eval_one_bit, one_pow] at hle
  have h4 : log c = log ((K : ℝ) + 1) + log t := log_mul hK.ne' h0.ne'
  linarith

/-- The function `E log (K + 1) - log p` is strictly decreasing in `p`. -/
theorem psi_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) (M : ℕ) :
    pair (fun k => log ((k : ℝ) + 1)) (bit b ^ M) - log b <
      pair (fun k => log ((k : ℝ) + 1)) (bit a ^ M) - log a := by
  have hb0 : 0 < b := ha.trans hab
  have ht0 : 0 < a / b := div_pos ha hb0
  have ht1 : a / b < 1 := (div_lt_one hb0).2 hab
  have h1 := pair_pow_lt hb0 hb M fun K => (show 1 * log ((K : ℝ) + 1) + 1 * log (a / b) < _ by
    have := thin_log ht0 ht1 K; linarith)
  rw [pair_lin 1 1 (fun k : ℕ => log ((k : ℝ) + 1)) (fun _ => log (a / b)), pair_const,
    thinning, div_mul_cancel₀ _ hb0.ne', log_div ha.ne' hb0.ne'] at h1
  simp only [eval_pow, eval_one_bit, one_pow] at h1
  linarith

/-! ### Properties of a maximizer -/

/-- The product without the factor `i`. -/
noncomputable def rest {m : ℕ} (q : Fin m → ℝ) (i : Fin m) : ℝ[X] :=
  ∏ j ∈ univ.erase i, bit (q j)

theorem bits_update {m : ℕ} (q : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    bits (Function.update q i t) = bit t * rest q i := by
  rw [bits, rest, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

theorem bits_eq_rest {m : ℕ} (q : Fin m → ℝ) (i : Fin m) : bits q = bit (q i) * rest q i := by
  rw [← bits_update, Function.update_eq_self]

theorem coeff_bits_nonneg {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (s : Finset (Fin m)) (k : ℕ) : 0 ≤ (∏ i ∈ s, bit (q i)).coeff k := by
  induction s using Finset.induction_on generalizing k with
  | empty => rw [prod_empty, coeff_one]; split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [prod_insert ha]
    have h1 := (hq a).1
    have h2 : 0 ≤ 1 - q a := by linarith [(hq a).2]
    rcases k with _ | k
    · rw [coeff_bit_mul_zero]; exact mul_nonneg h2 (ih 0)
    · rw [coeff_bit_mul_succ]
      exact add_nonneg (mul_nonneg h2 (ih _)) (mul_nonneg h1 (ih _))

theorem natDegree_rest_le {m : ℕ} (q : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (rest q i).natDegree ≤ m := by
  refine (natDegree_prod_le _ _).trans ?_
  refine (sum_le_sum fun j (_ : j ∈ univ.erase i) => natDegree_bit_le (q j)).trans ?_
  simp

theorem eval_rest {m : ℕ} (q : Fin m → ℝ) (i : Fin m) : (rest q i).eval 1 = 1 := by
  simp [rest, eval_prod]

/-- `q` maximizes the entropy among all parameter vectors. -/
def IsMaximizer {m : ℕ} (q : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ ∀ q' : Fin m → ℝ, (∀ i, 0 ≤ q' i ∧ q' i ≤ 1) → Hb q' ≤ Hb q

theorem update_mem {m : ℕ} {q : Fin m → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (i : Fin m) {t : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 1) (j : Fin m) :
    0 ≤ Function.update q i t j ∧ Function.update q i t j ≤ 1 := by
  by_cases h : j = i
  · subst h; simpa using ht
  · rw [Function.update_of_ne h]; exact hq j

theorem IsMaximizer.interior {m : ℕ} {q : Fin m → ℝ} (hq : IsMaximizer q) (i : Fin m) :
    0 < q i ∧ q i < 1 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := i.2; omega⟩
  set R := rest q i with hR
  have hRn : ∀ k, 0 ≤ R.coeff k := coeff_bits_nonneg hq.1 _
  have hRd : R.natDegree ≤ m := natDegree_rest_le q i
  have hXn : ∀ k, 0 ≤ (X * R).coeff k := fun k => by
    rcases k with _ | k
    · simp
    · rw [coeff_X_mul]; exact hRn k
  have hRtop : R.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  -- the two extreme values have the same entropy
  have hshift : ∑ k ∈ range (m + 2), negMulLog ((X * R).coeff k) =
      ∑ k ∈ range (m + 2), negMulLog (R.coeff k) := by
    rw [sum_range_succ', sum_range_succ (fun k => negMulLog (R.coeff k)), hRtop]
    simp [coeff_X_mul]
  -- the fair bit is strictly better
  have hdiff : ∃ k ∈ range (m + 2), R.coeff k ≠ (X * R).coeff k := by
    by_contra hc
    push Not at hc
    have hz : ∀ k < m + 2, R.coeff k = 0 := by
      intro k
      induction k with
      | zero => intro h; rw [hc 0 (mem_range.2 h)]; simp
      | succ k ih =>
        intro h
        rw [hc _ (mem_range.2 h), coeff_X_mul]; exact ih (by omega)
    have h1 := sum_coeff_of_eval hRd
    rw [eval_rest, sum_eq_zero fun k hk => hz k (by have := mem_range.1 hk; omega)] at h1
    exact zero_ne_one h1
  have hhalf : ∑ k ∈ range (m + 2), negMulLog (R.coeff k) < Hb (Function.update q i (1 / 2)) := by
    have key : ∀ k, (1 / 2 : ℝ) * negMulLog (R.coeff k) + 1 / 2 * negMulLog ((X * R).coeff k) ≤
        negMulLog ((bits (Function.update q i (1 / 2))).coeff k) ∧
        (R.coeff k ≠ (X * R).coeff k →
          (1 / 2 : ℝ) * negMulLog (R.coeff k) + 1 / 2 * negMulLog ((X * R).coeff k) <
          negMulLog ((bits (Function.update q i (1 / 2))).coeff k)) := fun k => by
      have e : (bits (Function.update q i (1 / 2))).coeff k =
          (1 / 2 : ℝ) • R.coeff k + (1 / 2 : ℝ) • (X * R).coeff k := by
        rw [bits_update, coeff_bit_mul]; simp only [smul_eq_mul]; ring
      rw [e]
      exact ⟨concaveOn_negMulLog.2 (hRn k) (hXn k) (by norm_num) (by norm_num) (by norm_num),
        fun hne => strictConcaveOn_negMulLog.2 (hRn k) (hXn k) hne (by norm_num) (by norm_num)
          (by norm_num)⟩
    obtain ⟨a, ha, hne⟩ := hdiff
    have := sum_lt_sum (fun k (_ : k ∈ range (m + 2)) => (key k).1) ⟨a, ha, (key a).2 hne⟩
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hshift] at this
    rw [Hb]
    linarith
  have hle := hq.2 _ (update_mem hq.1 i (t := 1 / 2) (by norm_num))
  have hHb : Hb q = ∑ k ∈ range (m + 2),
      negMulLog (R.coeff k + q i * ((X * R).coeff k - R.coeff k)) := by
    rw [Hb, bits_eq_rest q i]
    exact sum_congr rfl fun k _ => by rw [coeff_bit_mul]
  obtain ⟨h0, h1⟩ := hq.1 i
  constructor
  · refine lt_of_le_of_ne h0 fun h => ?_
    rw [← h] at hHb
    simp only [zero_mul, add_zero] at hHb
    linarith
  · refine lt_of_le_of_ne h1 fun h => ?_
    rw [h] at hHb
    simp only [one_mul, add_sub_cancel] at hHb
    rw [hshift] at hHb
    linarith

theorem bit_mul_bit (x y : ℝ) :
    bit x * bit y = (C (1 - (x + y)) + C (x + y) * X) + C (x * y) * (1 - X) ^ 2 := by
  simp only [bit, C_sub, C_add, C_mul, C_1]; ring

theorem IsMaximizer.pair_eq {m : ℕ} {q : Fin m → ℝ} (hq : IsMaximizer q) (i j : Fin m) :
    q i = q j := by
  by_contra hne
  have hij : i ≠ j := fun h => hne (by rw [h])
  have hint := hq.interior
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by
    have h1 := i.2; have h2 := j.2
    have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    omega⟩
  set a := (q i + q j) / 2 with ha
  set q' := Function.update (Function.update q i a) j a with hq'
  set R := ∏ l ∈ (univ.erase i).erase j, bit (q l) with hR
  have haint : 0 < a ∧ a < 1 := by
    have h1 := hint i; have h2 := hint j
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hq'int : ∀ l, 0 < q' l ∧ q' l < 1 := fun l => by
    simp only [hq', Function.update_apply]
    split_ifs
    · exact haint
    · exact haint
    · exact hint l
  have hjmem : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
  have split : ∀ v : Fin (m + 2) → ℝ, bits v =
      bit (v i) * bit (v j) * ∏ l ∈ (univ.erase i).erase j, bit (v l) := fun v => by
    rw [bits, ← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase _ _ hjmem, mul_assoc]
  have hRn : Nice m R := by
    have := nice_prod ((univ.erase i).erase j) hint
    rwa [card_erase_of_mem hjmem, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      at this
  have e1 : bits q = (C (1 - (q i + q j)) + C (q i + q j) * X) * R +
      C (q i * q j) * ((1 - X) ^ 2 * R) := by
    rw [split q, bit_mul_bit]; ring
  have e2 : bits q' = (C (1 - (q i + q j)) + C (q i + q j) * X) * R +
      C (a * a) * ((1 - X) ^ 2 * R) := by
    have h1 : q' i = a := by simp [hq', Function.update_of_ne hij]
    have h2 : q' j = a := by simp [hq']
    have h3 : ∏ l ∈ (univ.erase i).erase j, bit (q' l) = R :=
      prod_congr rfl fun l hl => by
        have h4 := ne_of_mem_erase hl
        have h5 := ne_of_mem_erase (mem_of_mem_erase hl)
        rw [hq', Function.update_of_ne h4, Function.update_of_ne h5]
    rw [split q', h1, h2, h3, bit_mul_bit, show a + a = q i + q j by rw [ha]; ring]; ring
  have hN : Nice (m + 2) (bits q) := by simpa [bits] using nice_prod univ hint
  have hN' : Nice (m + 2) (bits q') := by simpa [bits] using nice_prod univ hq'int
  set δ := a * a - q i * q j with hδ
  have hδ0 : 0 < δ := by
    have : δ = ((q i - q j) / 2) ^ 2 := by rw [hδ, ha]; ring
    rw [this]
    have := sub_ne_zero.2 hne
    positivity
  have hcoef : ∀ k, (bits q).coeff k = (bits q').coeff k - δ * ((1 - X) ^ 2 * R).coeff k :=
    fun k => by
      rw [e1, e2, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, hδ]; ring
  have hsum : ∑ k ∈ range (m + 3), (bits q).coeff k = ∑ k ∈ range (m + 3), (bits q').coeff k := by
    rw [sum_coeff_of_eval hN.deg, sum_coeff_of_eval hN'.deg, eval_one_bits, eval_one_bits]
  have hgibbs := gibbs_lt (s := range (m + 3)) (f := (bits q).coeff) (g := (bits q').coeff)
    (fun k hk => hN.pos k (by have := mem_range.1 hk; omega))
    (fun k hk => hN'.pos k (by have := mem_range.1 hk; omega)) hsum (a := 0) (by simp) (by
      rw [hcoef 0]
      have h1 : ((1 - X) ^ 2 * R).coeff 0 = R.coeff 0 := by simp [mul_coeff_zero, sq]
      rw [h1]
      have := mul_pos hδ0 (hRn.pos 0 (by omega))
      intro h; linarith)
  -- the second difference of `log` of the new law is nonpositive
  have hlog : pair (fun k => log ((bits q').coeff k)) ((1 - X) ^ 2 * R) ≤ 0 := by
    have hp : ∀ Q : ℝ[X], pair (fun k => log ((bits q').coeff k)) ((1 - X) ^ 2 * Q) =
        pair (fun k => log ((bits q').coeff k) - 2 * log ((bits q').coeff (k + 1)) +
          log ((bits q').coeff (k + 2))) Q := fun Q => by
      induction Q using Polynomial.induction_on' with
      | add P Q hP hQ => rw [mul_add, map_add, map_add, hP, hQ]
      | monomial k c =>
        have : (1 - X) ^ 2 * monomial k c =
            monomial k c - (monomial (k + 1) (2 * c)) + monomial (k + 2) c := by
          simp only [← C_mul_X_pow_eq_monomial, C_mul]
          rw [show (C 2 : ℝ[X]) = 2 from rfl]; ring
        rw [this, map_add, map_sub, pair_monomial, pair_monomial, pair_monomial, pair_monomial]
        ring
    rw [hp, pair_eq_sum _ hRn.deg]
    refine sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos (hRn.nonneg k) ?_
    have hk := mem_range.1 hk
    have p0 := hN'.pos k (by omega)
    have p1 := hN'.pos (k + 1) (by omega)
    have p2 := hN'.pos (k + 2) (by omega)
    have := log_le_log (mul_pos p0 p2) (hN'.lc k)
    rw [log_mul p0.ne' p2.ne', log_pow] at this
    push_cast at this
    linarith
  have hE : ((1 - X) ^ 2 * R).natDegree ≤ m + 2 := by
    refine natDegree_mul_le.trans ?_
    have h1 : ((1 - X : ℝ[X]) ^ 2).natDegree ≤ 2 := by compute_degree
    have := hRn.deg
    omega
  rw [pair_eq_sum _ hE] at hlog
  have hle := hq.2 q' fun l => ⟨(hq'int l).1.le, (hq'int l).2.le⟩
  have e3 : -∑ k ∈ range (m + 3), (bits q).coeff k * log ((bits q').coeff k) =
      Hb q' + δ * ∑ k ∈ range (m + 2 + 1), ((1 - X) ^ 2 * R).coeff k * log ((bits q').coeff k) := by
    rw [Hb, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hcoef k, negMulLog]; ring
  rw [e3] at hgibbs
  have h4 := mul_nonpos_of_nonneg_of_nonpos hδ0.le hlog
  have h5 : Hb q = ∑ k ∈ range (m + 3), negMulLog ((bits q).coeff k) := rfl
  linarith

theorem deriv_aux (a d x : ℝ) (h : 0 < a + x * d) :
    HasDerivAt (fun t => negMulLog (a + t * d)) ((-log (a + x * d) - 1) * d) x := by
  have h1 : HasDerivAt (fun t : ℝ => a + t * d) d x := by
    simpa using ((hasDerivAt_id x).mul_const d).const_add a
  exact HasDerivAt.comp x (hasDerivAt_negMulLog h.ne') h1

/-- The derivative of the entropy in one parameter vanishes at a maximizer. -/
theorem IsMaximizer.critical {m : ℕ} {q : Fin (m + 1) → ℝ} (hq : IsMaximizer q)
    (i : Fin (m + 1)) : ∑ k ∈ range (m + 1),
      (rest q i).coeff k * (log ((bits q).coeff (k + 1)) - log ((bits q).coeff k)) = 0 := by
  have hint := hq.interior
  set R := rest q i with hR
  have hRd : R.natDegree ≤ m := natDegree_rest_le q i
  have hN : Nice (m + 1) (bits q) := by simpa [bits] using nice_prod univ hint
  set D : ℕ → ℝ := fun k => (X * R).coeff k - R.coeff k with hD
  have hbits : ∀ k, (bits q).coeff k = R.coeff k + q i * D k := fun k => by
    rw [bits_eq_rest q i, coeff_bit_mul]
  have hder : HasDerivAt (fun t => ∑ k ∈ range (m + 2), negMulLog (R.coeff k + t * D k))
      (∑ k ∈ range (m + 2), (-log ((bits q).coeff k) - 1) * D k) (q i) := by
    refine HasDerivAt.fun_sum fun k hk => ?_
    have hpos := hN.pos k (by have := mem_range.1 hk; omega)
    rw [hbits k] at hpos ⊢
    exact deriv_aux _ _ _ hpos
  have hloc : IsLocalMax (fun t => ∑ k ∈ range (m + 2), negMulLog (R.coeff k + t * D k)) (q i) := by
    have hnhds : Set.Ioo (0 : ℝ) 1 ∈ nhds (q i) := isOpen_Ioo.mem_nhds (hint i)
    filter_upwards [hnhds] with t ht
    have h1 := hq.2 _ (update_mem hq.1 i (t := t) ⟨ht.1.le, ht.2.le⟩)
    rw [Hb, Hb, bits_update, bits_eq_rest q i] at h1
    simpa only [coeff_bit_mul] using h1
  have hz := hloc.hasDerivAt_eq_zero hder
  have htop : R.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have shift : ∀ g : ℕ → ℝ, ∑ k ∈ range (m + 2), g k * D k =
      ∑ k ∈ range (m + 1), R.coeff k * (g (k + 1) - g k) := fun g => by
    simp only [hD, mul_sub, sum_sub_distrib]
    have a1 : ∑ k ∈ range (m + 2), g k * (X * R).coeff k =
        ∑ k ∈ range (m + 1), R.coeff k * g (k + 1) := by
      rw [sum_range_succ', coeff_X_mul_zero, mul_zero, add_zero]
      exact sum_congr rfl fun k _ => by rw [coeff_X_mul, mul_comm]
    have a2 : ∑ k ∈ range (m + 2), g k * R.coeff k = ∑ k ∈ range (m + 1), R.coeff k * g k := by
      rw [sum_range_succ, htop, mul_zero, add_zero]
      exact sum_congr rfl fun k _ => mul_comm _ _
    rw [a1, a2]
  rw [shift fun k => -log ((bits q).coeff k) - 1] at hz
  rw [← neg_eq_zero, ← sum_neg_distrib, ← hz]
  exact sum_congr rfl fun k _ => by ring

theorem IsMaximizer.eq_half {m : ℕ} {q : Fin m → ℝ} (hq : IsMaximizer q) (i : Fin m) :
    q i = 1 / 2 := by
  obtain ⟨M, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := i.2; omega⟩
  have hint := hq.interior i
  have hcrit := hq.critical i
  set p := q i with hp
  have hall : ∀ j, q j = p := fun j => hq.pair_eq j i
  have hu : 0 < 1 - p := by linarith [hint.2]
  have e1 : rest q i = bit p ^ M := by
    rw [rest, prod_congr rfl fun j _ => by rw [hall j], prod_const]; simp
  have e2 : bits q = bit p ^ (M + 1) := by
    rw [bits, prod_congr rfl fun j _ => by rw [hall j], prod_const]; simp
  rw [e1, e2] at hcrit
  have hlog : ∀ k ∈ range (M + 1), log ((bit p ^ (M + 1)).coeff (k + 1)) -
      log ((bit p ^ (M + 1)).coeff k) =
        log (((M - k : ℕ) : ℝ) + 1) - log ((k : ℝ) + 1) + (log p - log (1 - p)) := by
    intro k hk
    have hk : k ≤ M := by simpa [Nat.lt_succ_iff] using hk
    have hpos : ∀ l ≤ M + 1, 0 < (bit p ^ (M + 1)).coeff l := fun l hl => by
      rw [coeff_bit_pow hint.1.ne' _ _ hl]
      have := Nat.choose_pos hl
      have := hint.1
      positivity
    have rel : (bit p ^ (M + 1)).coeff (k + 1) * (((k : ℝ) + 1) * (1 - p)) =
        (bit p ^ (M + 1)).coeff k * ((((M - k : ℕ) : ℝ) + 1) * p) := by
      rw [coeff_bit_pow hint.1.ne' _ _ (by omega), coeff_bit_pow hint.1.ne' _ _ (by omega),
        show M + 1 - (k + 1) = M - k by omega, show M + 1 - k = (M - k) + 1 by omega]
      have h2 : ((M + 1).choose (k + 1) : ℝ) * (k + 1) = (M + 1).choose k * ((M - k : ℕ) + 1) := by
        have := Nat.choose_succ_right_eq (M + 1) k
        rw [show M + 1 - k = (M - k) + 1 by omega] at this
        exact_mod_cast this
      rw [pow_succ, pow_succ]
      linear_combination p ^ k * p * (1 - p) ^ (M - k) * (1 - p) * h2
    have := congrArg log rel
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have hk2 : (0 : ℝ) < ((M - k : ℕ) : ℝ) + 1 := by positivity
    rw [log_mul (hpos _ (by omega)).ne' (mul_pos hk1 hu).ne', log_mul hk1.ne' hu.ne',
      log_mul (hpos _ (by omega)).ne' (mul_pos hk2 hint.1).ne', log_mul hk2.ne' hint.1.ne'] at this
    linarith
  rw [sum_congr rfl fun k hk => by rw [hlog k hk]] at hcrit
  have hS : ∑ k ∈ range (M + 1), (bit p ^ M).coeff k = 1 := by
    rw [sum_coeff_of_eval (natDegree_bit_pow_le p M), eval_pow, eval_one_bit, one_pow]
  have hrefl : ∑ k ∈ range (M + 1), (bit p ^ M).coeff k * log (((M - k : ℕ) : ℝ) + 1) =
      pair (fun k => log ((k : ℝ) + 1)) (bit (1 - p) ^ M) := by
    rw [pair_eq_sum _ (natDegree_bit_pow_le _ M),
      ← sum_range_reflect (fun k => (bit (1 - p) ^ M).coeff k * log ((k : ℝ) + 1))]
    refine sum_congr rfl fun k hk => ?_
    have hk : k ≤ M := by simpa [Nat.lt_succ_iff] using hk
    rw [show M + 1 - 1 - k = M - k by omega, coeff_bit_pow hint.1.ne' _ _ hk,
      coeff_bit_pow hu.ne' _ _ (Nat.sub_le M k), Nat.choose_symm hk, sub_sub_cancel,
      Nat.sub_sub_self hk]
    ring
  have hmain : pair (fun k => log ((k : ℝ) + 1)) (bit (1 - p) ^ M) - log (1 - p) =
      pair (fun k => log ((k : ℝ) + 1)) (bit p ^ M) - log p := by
    rw [← hrefl, pair_eq_sum _ (natDegree_bit_pow_le p M)]
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hS] at hcrit
    linarith
  rcases lt_trichotomy p (1 / 2) with h | h | h
  · exact absurd hmain (psi_lt hint.1 (by linarith) (by linarith [hint.1]) M).ne
  · exact h
  · exact absurd hmain (psi_lt hu (by linarith) hint.2 M).ne'

theorem continuous_Hb {m : ℕ} : Continuous (Hb : (Fin m → ℝ) → ℝ) :=
  continuous_finsetSum _ fun k _ => continuous_negMulLog.comp (continuous_coeff_bits k)

/-- **The binary theorem.** Fair bits maximize the entropy, and nothing else does. -/
theorem binary {m : ℕ} (q : Fin m → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    Hb q ≤ Hb (fun _ : Fin m => (1 / 2 : ℝ)) ∧
      (Hb q = Hb (fun _ : Fin m => (1 / 2 : ℝ)) → ∀ i, q i = 1 / 2) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin m => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨q₀, h0, hmax⟩ := hK.exists_isMaxOn ⟨q, fun i _ => hq i⟩ continuous_Hb.continuousOn
  have hM : IsMaximizer q₀ := ⟨fun i => h0 i trivial, fun q' hq' => hmax fun i _ => hq' i⟩
  have e : q₀ = fun _ => 1 / 2 := funext hM.eq_half
  rw [← e]
  refine ⟨hM.2 q hq, fun h => ?_⟩
  exact IsMaximizer.eq_half (q := q) ⟨hq, fun q' hq' => h ▸ hM.2 q' hq'⟩

end CarryBits
