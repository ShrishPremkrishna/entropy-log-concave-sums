import CarryBits.Statement
import CarryBits.Binary
import CarryBits.Extremal

/-!
# Summing the entropy over residues (Section 3 of the paper)
-/

open Finset Polynomial Real

namespace CarryBits

theorem entropy_eq_sum {p : ℕ → ℝ} {N : ℕ} (hp : ∀ k, N ≤ k → p k = 0) :
    entropy p = ∑ k ∈ range N, negMulLog (p k) := by
  rw [entropy, tsum_eq_sum (s := range N)]
  · exact sum_congr rfl fun k _ => by rw [negMulLog]; ring
  · intro k hk
    rw [hp k (by simpa using hk)]; simp

theorem h_eq (m : ℕ) : h m = Hb (fun _ : Fin m => (1 / 2 : ℝ)) := by
  rw [h, entropy_eq_sum (N := m + 1), Hb, bits_half]
  · refine sum_congr rfl fun k hk => ?_
    have hk : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
    have e : (2 : ℝ) ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add]; congr 1; omega
    rw [coeff_bit_pow (by norm_num) m k hk, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, e,
      div_pow, div_pow]
    congr 1
    rw [one_pow, one_pow]
    field_simp
  · intro k hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem sum_group (f : ℕ → ℝ) (r N : ℕ) :
    ∑ m ∈ range (r * N), f m = ∑ j ∈ range r, ∑ k ∈ range N, f (r * k + j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => (sum_range_succ _ _).symm

/-- The number of bits on residue `j`. -/
def N (n j : ℕ) : ℕ := if j = 0 then n else n - 1

theorem N_le (n j : ℕ) : N n j ≤ n := by unfold N; split_ifs <;> omega

theorem sum_coeff_bits {m n : ℕ} (hmn : m ≤ n) (q : Fin m → ℝ) :
    ∑ k ∈ range (n + 1), (bits q).coeff k = 1 := by
  rw [sum_coeff_of_eval ((natDegree_bits_le q).trans hmn), eval_one_bits]

theorem sum_negMulLog_bits {m n : ℕ} (hmn : m ≤ n) (q : Fin m → ℝ) :
    ∑ k ∈ range (n + 1), negMulLog ((bits q).coeff k) = Hb q := by
  rw [Hb]
  symm
  refine sum_subset (range_subset_range.2 (by omega)) fun k _ hk => ?_
  rw [coeff_eq_zero_of_natDegree_lt ((natDegree_bits_le q).trans_lt (by simpa using hk))]
  exact negMulLog_zero

/-- The entropy in terms of the residue law `c` and the conditional laws. -/
theorem entropy_sections {n r : ℕ} (hr : 0 < r) {F : ℝ[X]} {c : ℕ → ℝ}
    {q : ∀ j, Fin (N n j) → ℝ} (h : ∀ j < r, sec r F j = C (c j) * bits (q j)) :
    ∑ m ∈ range (r * (n + 1)), negMulLog (F.coeff m) =
      ∑ j ∈ range r, (negMulLog (c j) + c j * Hb (q j)) := by
  rw [sum_group]
  refine sum_congr rfl fun j hj => ?_
  have e : ∀ k, F.coeff (r * k + j) = c j * (bits (q j)).coeff k := fun k => by
    rw [← coeff_sec hr, h j (mem_range.1 hj), coeff_C_mul]
  simp only [e, negMulLog_mul]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_coeff_bits (N_le n j),
    sum_negMulLog_bits (N_le n j), one_mul]

theorem Z_eq {n r : ℕ} (hr : 1 ≤ r) : Z n r = ∑ j ∈ range r, exp (h (N n j)) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [sum_range_succ']
  simp [Z, N]; ring

theorem Z_pos {n r : ℕ} (hr : 1 ≤ r) : 0 < Z n r := by
  rw [Z_eq hr]
  exact sum_pos (fun _ _ => exp_pos _) ⟨0, by simp; omega⟩

/-- One residue, with the case of equality. -/
theorem residue_term {c E L z : ℝ} (hc : 0 ≤ c) (hz : 0 < z) (hE : E ≤ L) :
    negMulLog c + c * E ≤ c * log z + (exp L / z - c) ∧
      (negMulLog c + c * E = c * log z + (exp L / z - c) → c = exp L / z ∧ E = L) := by
  have hw : 0 < exp L / z := div_pos (exp_pos _) hz
  rcases hc.eq_or_lt with rfl | hc
  · simp only [negMulLog_zero, zero_mul, add_zero, zero_add, sub_zero]
    exact ⟨hw.le, fun h => absurd h hw.ne⟩
  · have hlog : log (exp L / z) = L - log z := by rw [log_div (exp_ne_zero _) hz.ne', log_exp]
    obtain ⟨h1, h2⟩ := gibbs_term hc hw
    rw [hlog] at h1 h2
    have h3 := mul_le_mul_of_nonneg_left hE hc.le
    refine ⟨by linarith, fun h => ?_⟩
    have h4 : c = exp L / z := by
      by_contra hne
      have := h2 hne
      linarith
    refine ⟨h4, le_antisymm hE ?_⟩
    by_contra hlt
    have := mul_lt_mul_of_pos_left (not_le.1 hlt) hc
    linarith

theorem Bitlike.eval_nonneg {m : ℕ} {Q : ℝ[X]} (hQ : Bitlike m Q) : 0 ≤ Q.eval 1 := by
  obtain ⟨c, q, hc, -, rfl⟩ := hQ
  simpa using hc

/-- The generating polynomial of the extremal sum. -/
noncomputable def extremal (n r : ℕ) : ℝ[X] :=
  fair r ^ (n - 1) * core r (exp (h n) / Z n r) (exp (h (n - 1)) / Z n r)

theorem sec_extremal' {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) {j : ℕ} (hj : j < r) :
    sec r (extremal n r) j =
      C (exp (h (N n j)) / Z n r) * bits (fun _ : Fin (N n j) => (1 / 2 : ℝ)) := by
  rw [extremal, sec_extremal hr hn _ _ hj, bits_half]
  unfold N
  split_ifs <;> rfl

theorem entropy_extremal {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∑ m ∈ range (r * (n + 1)), negMulLog ((extremal n r).coeff m) = log (Z n r) := by
  have hZ := Z_pos (n := n) (show 1 ≤ r by omega)
  rw [entropy_sections (n := n) (by omega) fun j hj => sec_extremal' hr hn hj]
  have e : ∀ j, negMulLog (exp (h (N n j)) / Z n r) + exp (h (N n j)) / Z n r *
      Hb (fun _ : Fin (N n j) => (1 / 2 : ℝ)) = exp (h (N n j)) / Z n r * log (Z n r) := by
    intro j
    rw [← h_eq, negMulLog, log_div (exp_ne_zero _) hZ.ne', log_exp]; ring
  simp only [e]
  rw [← sum_mul, ← sum_div, ← Z_eq (by omega), div_self hZ.ne', one_mul]

/-- The bound and its case of equality for generating polynomials. -/
theorem entropy_bound {n r : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) {F : ℝ[X]} (hd : F.natDegree ≤ n * r)
    (h1 : F.eval 1 = 1)
    (hF : ∀ j < r, Bitlike (if j = 0 then n else n - 1) (sec r F j)) :
    ∑ m ∈ range (r * (n + 1)), negMulLog (F.coeff m) ≤ log (Z n r) ∧
      (∑ m ∈ range (r * (n + 1)), negMulLog (F.coeff m) = log (Z n r) ↔ F = extremal n r) := by
  have hr0 : 0 < r := by omega
  have hZ := Z_pos (n := n) (show 1 ≤ r by omega)
  have : ∀ j, ∃ q : Fin (N n j) → ℝ, j < r → (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      sec r F j = C ((sec r F j).eval 1) * bits q := fun j => by
    by_cases hj : j < r
    · obtain ⟨q, hq⟩ := (hF j hj).exists_bits
      exact ⟨q, fun _ => hq⟩
    · exact ⟨fun _ => 0, fun h => absurd h hj⟩
  choose q hq using this
  set c : ℕ → ℝ := fun j => (sec r F j).eval 1 with hc
  have hc0 : ∀ j < r, 0 ≤ c j := fun j hj => (hF j hj).eval_nonneg
  have hsec : ∀ j < r, sec r F j = C (c j) * bits (q j) := fun j hj => (hq j hj).2
  have hcsum : ∑ j ∈ range r, c j = 1 := by
    have h2 : ∑ m ∈ range (r * (n + 1)), F.coeff m = 1 := by
      rw [← h1, eval_eq_sum_range' (n := r * (n + 1)) (by nlinarith)]; simp
    rw [← h2, sum_group]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have hdeg : (sec r F j).natDegree ≤ n := by
      rw [hsec j hj]
      exact (natDegree_C_mul_le _ _).trans ((natDegree_bits_le _).trans (N_le n j))
    simp only [hc]
    rw [← sum_coeff_of_eval hdeg]
    exact sum_congr rfl fun k _ => coeff_sec hr0 F j k
  have hterm := fun j (hj : j ∈ range r) => residue_term (hc0 j (mem_range.1 hj)) hZ
    (show Hb (q j) ≤ h (N n j) by
      rw [h_eq]; exact (binary (q j) (hq j (mem_range.1 hj)).1).1)
  have hright : ∑ j ∈ range r, (c j * log (Z n r) + (exp (h (N n j)) / Z n r - c j)) =
      log (Z n r) := by
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, ← Z_eq (by omega), hcsum,
      div_self hZ.ne']
    ring
  rw [entropy_sections hr0 hsec]
  refine ⟨(sum_le_sum fun j hj => (hterm j hj).1).trans_eq hright, fun heq => ?_, fun heq => ?_⟩
  · rw [← hright] at heq
    have hall := (sum_eq_sum_iff_of_le fun j hj => (hterm j hj).1).1 heq
    refine eq_of_sec hr0 fun j hj => ?_
    obtain ⟨e1, e2⟩ := (hterm j (mem_range.2 hj)).2 (hall j (mem_range.2 hj))
    have e3 := (binary (q j) (hq j hj).1).2 (by rw [e2, h_eq])
    rw [hsec j hj, sec_extremal' hr hn hj, e1, funext e3]
  · rw [← entropy_sections (n := n) hr0 hsec, heq, entropy_extremal hr hn]

end CarryBits
