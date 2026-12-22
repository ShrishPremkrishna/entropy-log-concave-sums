import Mathlib

/-!
# One sign change per period (Lemma 2.2 of the paper)
-/

open Finset

namespace CarryBits

/-- `r - 1` consecutive terms of one strict sign, followed by a term that is zero or of
the same sign. -/
def OneChange (r : ℕ) (a : ℤ → ℝ) : Prop :=
  ∃ c : ℤ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ (∀ i : ℤ, 0 < i → i < r → 0 < σ * a (c + i)) ∧
    0 ≤ σ * a (c + r)

/-- The product with `p` in terms of evaluated sections. -/
def conv (r : ℕ) (p : ℕ → ℝ) (a : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ k ∈ range (r + 1), p k * a (j - k)

theorem ratio {r : ℕ} {p : ℕ → ℝ} (hp : ∀ k ≤ r, 0 < p k)
    (hlc : ∀ k, k + 2 ≤ r → p k * p (k + 2) ≤ p (k + 1) ^ 2) {i l : ℕ} (hil : i ≤ l)
    (hl : l + 1 ≤ r) : p i * p (l + 1) ≤ p (i + 1) * p l := by
  induction l, hil using Nat.le_induction with
  | base => exact (mul_comm _ _).le
  | succ l hil ih =>
    have h1 := ih (by omega)
    have h2 := hlc l (by omega)
    have hl0 := hp l (by omega)
    have hl1 := hp (l + 1) (by omega)
    have hi := hp i (by omega)
    refine le_of_mul_le_mul_right ?_ hl0
    calc p i * p (l + 1 + 1) * p l = p i * (p l * p (l + 2)) := by ring
      _ ≤ p i * p (l + 1) ^ 2 := by gcongr
      _ = (p i * p (l + 1)) * p (l + 1) := by ring
      _ ≤ (p (i + 1) * p l) * p (l + 1) := by gcongr
      _ = p (i + 1) * p (l + 1) * p l := by ring

/-- Once the convolution is nonpositive it is negative at the next step. -/
theorem conv_step {r : ℕ} {p : ℕ → ℝ} {a : ℤ → ℝ} (hp : ∀ k ≤ r, 0 < p k)
    (hlc : ∀ k, k + 2 ≤ r → p k * p (k + 2) ≤ p (k + 1) ^ 2)
    (hneg : ∀ i : ℤ, -r < i → i < 0 → 0 < a i) (h0 : 0 ≤ a 0)
    (hpos : ∀ i : ℤ, 0 < i → i < r → a i < 0) (hr : a r ≤ 0)
    {j : ℕ} (hj : 1 ≤ j) (hjr : j < r) (hb : conv r p a j ≤ 0) :
    conv r p a (j + 1) < 0 := by
  have e1 : conv r p a j = ∑ k ∈ range r, p k * a (j - k) + p r * a (j - r) := by
    rw [conv, sum_range_succ]
  have e2 : conv r p a (j + 1) =
      ∑ k ∈ range r, p (k + 1) * a (j - k) + p 0 * a (j + 1) := by
    rw [conv, sum_range_succ']
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      congr 2; push_cast; ring
  have hlast : 0 < p r * a (j - r) :=
    mul_pos (hp r le_rfl) (hneg _ (by omega) (by omega))
  have hD : ∑ k ∈ range r, p k * a (j - k) < 0 := by linarith
  have hnext : a (j + 1) ≤ 0 := by
    rcases Nat.lt_or_ge (j + 1) r with h | h
    · exact (hpos _ (by omega) (by omega)).le
    · have : ((j : ℤ) + 1) = r := by omega
      rw [this]; exact hr
  obtain ⟨K, rfl⟩ : ∃ K, j = K + 1 := ⟨j - 1, by omega⟩
  have hK : 0 < p K := hp K (by omega)
  have hK1 : 0 < p (K + 1) := hp _ (by omega)
  have key : p K * ∑ k ∈ range r, p (k + 1) * a ((K + 1 : ℕ) - k) ≤
      p (K + 1) * ∑ k ∈ range r, p k * a ((K + 1 : ℕ) - k) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk := mem_range.1 hk
    rcases Nat.lt_or_ge K k with h | h
    · have ha : 0 ≤ a ((K + 1 : ℕ) - k) := by
        rcases eq_or_lt_of_le (show K + 1 ≤ k by omega) with h' | h'
        · rw [show (((K + 1 : ℕ) : ℤ) - k) = 0 by omega]; exact h0
        · exact (hneg _ (by omega) (by omega)).le
      nlinarith [mul_le_mul_of_nonneg_right (ratio hp hlc h.le (by omega)) ha]
    · have ha : a ((K + 1 : ℕ) - k) ≤ 0 := (hpos _ (by omega) (by omega)).le
      nlinarith [mul_le_mul_of_nonpos_right (ratio hp hlc h (by omega)) ha]
  have h3 : ∑ k ∈ range r, p (k + 1) * a ((K + 1 : ℕ) - k) < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hK.le hc, mul_neg_of_pos_of_neg hK1 hD]
  rw [e2]
  nlinarith [mul_nonneg (hp 0 (by omega)).le (neg_nonneg.2 hnext)]

theorem conv_shift {r : ℕ} {p : ℕ → ℝ} {a : ℤ → ℝ} {s : ℝ}
    (hs : ∀ j, a (j - r) = -s * a j) (j : ℤ) :
    conv r p a (j - r) = -s * conv r p a j := by
  rw [conv, conv, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show j - r - k = j - k - r by ring, hs]; ring

/-- The normalized form of the sign lemma. -/
theorem conv_normal {r : ℕ} {p : ℕ → ℝ} {a : ℤ → ℝ} {s : ℝ} (hr2 : 2 ≤ r) (hs0 : 0 < s)
    (hs : ∀ j, a (j - r) = -s * a j) (hp : ∀ k ≤ r, 0 < p k)
    (hlc : ∀ k, k + 2 ≤ r → p k * p (k + 2) ≤ p (k + 1) ^ 2)
    (hneg : ∀ i : ℤ, -r < i → i < 0 → 0 < a i) (h0 : 0 ≤ a 0) :
    OneChange r (conv r p a) ∧ ∀ j : ℕ, 1 ≤ j → j ≤ r → conv r p a j = 0 →
      a j < 0 ∧ ∀ i : ℕ, 0 < i → i < r → conv r p a (j + i) < 0 := by
  have hpos : ∀ i : ℤ, 0 < i → i < r → a i < 0 := fun i h1 h2 => by
    have := hneg (i - r) (by omega) (by omega)
    rw [hs] at this
    nlinarith
  have hr : a r ≤ 0 := by
    have := hs r
    rw [sub_self] at this
    nlinarith
  have step := fun (j : ℕ) hj hjr => conv_step (j := j) hp hlc hneg h0 hpos hr hj hjr
  set b := conv r p a with hbdef
  have hbs : ∀ j, b (j - r) = -s * b j := conv_shift hs
  -- after the first nonpositive term everything is negative up to `r`
  have down : ∀ i : ℕ, 1 ≤ i → b i ≤ 0 → ∀ l : ℕ, i < l → l ≤ r → b l < 0 := by
    intro i hi hbi l hil
    induction l, hil using Nat.le_induction with
    | base => intro hl; exact_mod_cast step i hi (by omega) hbi
    | succ l hl ih =>
      intro hl'
      exact_mod_cast step l (by omega) (by omega) (ih (by omega)).le
  -- the `r - 1` terms after the first nonpositive one
  have after : ∀ i : ℕ, 1 ≤ i → i ≤ r → b i ≤ 0 → (∀ l : ℕ, 1 ≤ l → l < i → 0 < b l) →
      ∀ l : ℕ, 0 < l → l < r → b (i + l) < 0 := by
    intro i hi hir hbi hfirst l hl hlr
    rcases Nat.lt_or_ge r (i + l) with h | h
    · have h1 := hfirst (i + l - r) (by omega) (by omega)
      have h2 := hbs (i + l)
      rw [show ((i : ℤ) + l - r) = ((i + l - r : ℕ) : ℤ) by omega] at h2
      nlinarith
    · exact_mod_cast down i hi hbi (i + l) (by omega) h
  constructor
  · by_cases hall : ∀ l : ℕ, 1 ≤ l → l ≤ r → 0 < b l
    · refine ⟨0, 1, Or.inl rfl, fun i h1 h2 => ?_, ?_⟩
      · have := hall i.toNat (by omega) (by omega)
        rw [Int.toNat_of_nonneg h1.le] at this
        simpa using this
      · simpa using (hall r (by omega) le_rfl).le
    · push Not at hall
      classical
      have hex : ∃ l : ℕ, 1 ≤ l ∧ l ≤ r ∧ b l ≤ 0 := hall
      obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
      have hmin : ∀ l : ℕ, 1 ≤ l → l < Nat.find hex → 0 < b l := fun l hl hl' => by
        by_contra hc
        exact Nat.find_min hex hl' ⟨hl, by omega, not_lt.1 hc⟩
      set i := Nat.find hex
      have haft := after i h1 h2 h3 hmin
      rcases h3.lt_or_eq with h3 | h3
      · refine ⟨i - 1, -1, Or.inr rfl, fun l hl hl' => ?_, ?_⟩
        · rcases eq_or_lt_of_le (show 1 ≤ l by omega) with h | h
          · rw [← h, sub_add_cancel]; linarith
          · have := haft (l - 1).toNat (by omega) (by omega)
            rw [Int.toNat_of_nonneg (by omega)] at this
            rw [show (i : ℤ) - 1 + l = i + (l - 1) by ring]; linarith
        · have := haft (r - 1) (by omega) (by omega)
          rw [show (i : ℤ) - 1 + r = i + (r - 1 : ℕ) by omega]; linarith
      · refine ⟨i, -1, Or.inr rfl, fun l hl hl' => ?_, ?_⟩
        · have := haft l.toNat (by omega) (by omega)
          rw [Int.toNat_of_nonneg hl.le] at this
          linarith
        · have := hbs (i + r)
          rw [add_sub_cancel_right, h3] at this
          have : b (i + r) = 0 := by
            rcases mul_eq_zero.1 this.symm with h | h
            · linarith
            · exact h
          rw [this]; simp
  · intro j hj hjr hbj
    have hfirst : ∀ l : ℕ, 1 ≤ l → l < j → 0 < b l := fun l hl hlj => by
      by_contra hc
      exact (down l hl (not_lt.1 hc) j hlj hjr).ne hbj
    refine ⟨?_, after j hj hjr hbj.le hfirst⟩
    rcases Nat.lt_or_ge j r with h | h
    · exact hpos _ (by omega) (by omega)
    · obtain rfl : j = r := by omega
      refine lt_of_le_of_ne hr fun har => ?_
      have ha0 : a 0 = 0 := by
        have := hs j; rw [sub_self, har] at this; simpa using this
      have : b j < 0 := by
        rw [hbdef, conv]
        refine sum_neg' (fun k hk => ?_) ⟨1, by simp; omega, ?_⟩
        · have hk := mem_range.1 hk
          have hak : a (j - k) ≤ 0 := by
            rcases Nat.eq_zero_or_pos k with rfl | h0
            · simp [har]
            · rcases eq_or_lt_of_le (show k ≤ j by omega) with rfl | h'
              · simp [ha0]
              · exact (hpos _ (by omega) (by omega)).le
          nlinarith [hp k (by omega)]
        · have := hpos (j - (1 : ℕ)) (by omega) (by omega)
          nlinarith [hp 1 (by omega)]
      exact this.ne hbj

theorem shift_mul {r : ℕ} {s : ℝ} (hs0 : 0 < s) (q : ℤ) :
    ∃ w : ℝ, w ≠ 0 ∧ ∀ a : ℤ → ℝ, (∀ j, a (j - r) = -s * a j) →
      ∀ j, a (j + r * q) = w * a j := by
  induction q using Int.induction_on with
  | zero => exact ⟨1, one_ne_zero, fun a _ j => by simp⟩
  | succ q ih =>
    obtain ⟨w, hw, h⟩ := ih
    refine ⟨w * (-s)⁻¹, mul_ne_zero hw (inv_ne_zero (by linarith [hs0] : -s ≠ 0)),
      fun a ha j => ?_⟩
    have h1 := ha (j + r * (q + 1))
    rw [show j + (r : ℤ) * (q + 1) - r = j + r * q by ring, h a ha] at h1
    have : -s ≠ 0 := by linarith
    field_simp
    linarith
  | pred q ih =>
    obtain ⟨w, hw, h⟩ := ih
    refine ⟨-s * w, mul_ne_zero (by linarith) hw, fun a ha j => ?_⟩
    rw [show j + (r : ℤ) * (-q - 1) = j + r * (-q) - r by ring, ha, h a ha]; ring

/-- **Lemma 2.2.** -/
theorem sign_lemma {r : ℕ} {p : ℕ → ℝ} {a : ℤ → ℝ} {s : ℝ} (hr2 : 2 ≤ r) (hs0 : 0 < s)
    (hs : ∀ j, a (j - r) = -s * a j) (hp : ∀ k ≤ r, 0 < p k)
    (hlc : ∀ k, k + 2 ≤ r → p k * p (k + 2) ≤ p (k + 1) ^ 2) (ha : OneChange r a) :
    OneChange r (conv r p a) ∧ ∀ j : ℤ, conv r p a j = 0 →
      ∀ i : ℕ, 0 < i → i < r → 0 < a j * conv r p a (j + i) := by
  obtain ⟨c, σ, hσ, h1, h2⟩ := ha
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let a' : ℤ → ℝ := fun i => σ * a (c + r + i)
  have hconv : ∀ i, conv r p a' i = σ * conv r p a (c + r + i) := fun i => by
    rw [conv, conv, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [a']
    rw [show c + r + (i - k) = c + r + i - k by ring]; ring
  have hs' : ∀ j, a' (j - r) = -s * a' j := fun j => by
    simp only [a']
    rw [show c + r + (j - r) = c + r + j - r by ring, hs]; ring
  obtain ⟨h3, h4⟩ := conv_normal (a := a') hr2 hs0 hs' hp hlc
    (fun i hi hi' => by
      have := h1 (r + i) (by omega) (by omega)
      simpa only [a', add_assoc] using this)
    (by simpa [a'] using h2)
  constructor
  · obtain ⟨c', σ', hσ', h5, h6⟩ := h3
    refine ⟨c + r + c', σ' * σ, ?_, fun i hi hi' => ?_, ?_⟩
    · rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> norm_num
    · have := h5 i hi hi'
      rw [hconv] at this
      rw [mul_assoc, add_assoc]; exact this
    · rw [hconv] at h6
      rw [mul_assoc, add_assoc]; exact h6
  · intro j hj i hi hir
    -- bring `j` into the window
    have hr0 : (0 : ℤ) < r := by omega
    set q := (j - (c + r) - 1) / (r : ℤ)
    set m := (j - (c + r) - 1) % (r : ℤ)
    have hm : (r : ℤ) * q + m = j - (c + r) - 1 := Int.mul_ediv_add_emod _ _
    have hm0 : 0 ≤ m := Int.emod_nonneg _ hr0.ne'
    have hmr : m < r := Int.emod_lt_of_pos _ hr0
    obtain ⟨w, hw, hW⟩ := shift_mul (r := r) hs0 q
    have hj' : j = c + r + (m + 1) + r * q := by linarith
    have hcs : ∀ j, conv r p a (j - r) = -s * conv r p a j := conv_shift hs
    have e0 : conv r p a j = w * conv r p a (c + r + (m + 1)) := by
      rw [hj', hW _ hcs]
    have hz : conv r p a' ((m + 1).toNat : ℤ) = 0 := by
      rw [Int.toNat_of_nonneg (by omega), hconv]
      rw [e0] at hj
      rw [(mul_eq_zero.1 hj).resolve_left hw, mul_zero]
    obtain ⟨h5, h6⟩ := h4 (m + 1).toNat (by omega) (by omega) hz
    have h7 := h6 i hi hir
    rw [Int.toNat_of_nonneg (by omega)] at h5 h7
    rw [hconv] at h7
    simp only [a'] at h5
    have e1 : a j = w * a (c + r + (m + 1)) := by rw [hj', hW _ hs]
    have e2 : conv r p a (j + i) = w * conv r p a (c + r + (m + 1 + i)) := by
      rw [← hW _ hcs]; congr 1; rw [hj']; ring
    rw [e1, e2]
    have h8 := mul_pos_of_neg_of_neg h5 h7
    have hw2 : 0 < w * w := mul_self_pos.2 hw
    calc 0 < (w * w) * (σ * a (c + r + (m + 1)) * (σ * conv r p a (c + r + (m + 1 + i)))) :=
          mul_pos hw2 h8
      _ = (σ * σ) * (w * a (c + r + (m + 1)) * (w * conv r p a (c + r + (m + 1 + i)))) := by
          ring
      _ = _ := by rw [hσ2, one_mul]

/-- If one term vanishes, the `r - 1` terms before it have a common strict sign. -/
theorem OneChange.before_zero {r : ℕ} {a : ℤ → ℝ} {s : ℝ} (hr : 2 ≤ r) (hs0 : 0 < s)
    (hs : ∀ j, a (j - r) = -s * a j) (ha : OneChange r a) {j : ℤ} (hj : a j = 0)
    {i k : ℤ} (hi : 0 < i) (hir : i < r) (hk : 0 < k) (hkr : k < r) :
    0 < a (j - i) * a (j - k) := by
  obtain ⟨c, σ, hσ, h1, -⟩ := ha
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hr0 : (0 : ℤ) < r := by omega
  set q := (j - c - 1) / (r : ℤ)
  set m := (j - c - 1) % (r : ℤ)
  have hm : (r : ℤ) * q + m = j - c - 1 := Int.mul_ediv_add_emod _ _
  have hm0 : 0 ≤ m := Int.emod_nonneg _ hr0.ne'
  have hmr : m < r := Int.emod_lt_of_pos _ hr0
  obtain ⟨w, hw, hW⟩ := shift_mul (r := r) hs0 q
  have hj' : j = c + (m + 1) + r * q := by linarith
  have hm1 : m + 1 = r := by
    by_contra hne
    have h2 := h1 (m + 1) (by omega) (by omega)
    rw [hj', hW _ hs] at hj
    rw [(mul_eq_zero.1 hj).resolve_left hw, mul_zero] at h2
    exact h2.false
  have e : ∀ l : ℤ, a (j - l) = w * a (c + (r - l)) := fun l => by
    rw [← hW _ hs]; congr 1; rw [hj', hm1]; ring
  rw [e, e]
  have h2 := mul_pos (h1 (r - i) (by omega) (by omega)) (h1 (r - k) (by omega) (by omega))
  calc 0 < (w * w) * (σ * a (c + (r - i)) * (σ * a (c + (r - k)))) :=
        mul_pos (mul_self_pos.2 hw) h2
    _ = (σ * σ) * (w * a (c + (r - i)) * (w * a (c + (r - k)))) := by ring
    _ = _ := by rw [hσ2, one_mul]

end CarryBits
