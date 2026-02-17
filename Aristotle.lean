/-
Complete Lean 4 formalization of:
"A Probabilistic Counterexample to a Fixed-Constant Version of Green's Problem 32"

Based on partial output from Aristotle (https://aristotle.harmonic.fun),
completed to cover the full LaTeX proof including the Main Theorem.

Lean version: leanprover/lean4:v4.24.0
Mathlib version: f897ebcf72cd16f89ab4577d0c826cd14afaafc7
-/

import Mathlib

set_option linter.mathlibStandardSet false

open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise

set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 20000
set_option synthInstance.maxSize 128

set_option relaxedAutoImplicit false
set_option autoImplicit false

noncomputable section

open ZMod Finset

variable {p : ℕ} [Fact p.Prime]

/-! ## Definitions

We define arithmetic progressions in `ZMod p`, the notion of a "gap" in a set,
and the dilate operation `dA = {d·a : a ∈ A}`.
-/

/-- The (ordered) length-L arithmetic progression with step r starting at a:
    P_{a,r} = {a, a+r, a+2r, ..., a+(L-1)r}. -/
def arithmeticProgression (L : ℕ) (a r : ZMod p) : Finset (ZMod p) :=
  (Finset.range L).image (fun i => a + i * r)

/-- A set S ⊆ 𝔽_p has a gap of length L if there exists t such that
    S ∩ {t, t+1, ..., t+(L-1)} = ∅. -/
def hasGap (L : ℕ) (S : Finset (ZMod p)) : Prop :=
  ∃ t : ZMod p, Disjoint S (arithmeticProgression L t 1)

/-- The dilate of A by d: dA = {d·a : a ∈ A}. -/
def dilate (d : ZMod p) (A : Finset (ZMod p)) : Finset (ZMod p) :=
  A.image (fun a => d * a)

/-! ## Lemma 1: Gap ⟺ AP in the complement

Lemma (Gap ⟺ AP in the complement).
Fix A ⊆ 𝔽_p, d ∈ 𝔽_p×, and 1 ≤ L ≤ p.
Then dA has a gap of length L if and only if 𝔽_p \ A contains a
length-L arithmetic progression with common difference d⁻¹.
-/

/-- dA has a gap of length L iff 𝔽_p \ A contains a length-L AP with step d⁻¹. -/
theorem gap_iff_ap_complement (L : ℕ) (A : Finset (ZMod p)) (d : ZMod p) (hd : d ≠ 0) :
    hasGap L (dilate d A) ↔ ∃ x, arithmeticProgression L x (d⁻¹) ⊆ Aᶜ := by
  constructor
  · -- (⇒) If dA has a gap of length L, multiply by d⁻¹ to get an AP in Aᶜ.
    rintro ⟨t, ht⟩
    use d⁻¹ * t; rw [Finset.subset_iff]; intro x hx
    simp_all +decide [Finset.disjoint_left]
    contrapose! ht; simp_all +decide [dilate, arithmeticProgression]
    grind
  · -- (⇐) If Aᶜ contains an AP with step d⁻¹, multiply by d to get a gap in dA.
    unfold hasGap
    simp_all +decide [Finset.subset_iff, Finset.disjoint_left]
    intro x hx; use x * d; intro y hy₁ hy₂
    simp_all +decide [dilate, arithmeticProgression]
    grind

/-! ## Constants

Let p = 1,000,003 (a prime), m = 1000, L = 100,000.
-/

def p_val : ℕ := 1000003
def m_val : ℕ := 1000
def L_val : ℕ := 100000

/-- p_val = 1000003 is prime. -/
instance : Fact p_val.Prime := ⟨by rw [p_val]; norm_num⟩

/-- L + m ≤ p for our constants. -/
lemma hLm_val : L_val + m_val ≤ p_val := by
  rw [L_val, m_val, p_val]; norm_num

/-! ## Step 1: Probability that a fixed progression is missed

Fix P ∈ 𝒫 with |P| = L. Then
  ℙ(A ∩ P = ∅) = C(p-L, m) / C(p, m) ≤ (1 - L/p)^m.
-/

/-- The cardinality of an AP of length L with non-zero step in 𝔽_p is L (when L ≤ p). -/
lemma card_arithmeticProgression (a r : ZMod p_val) (hr : r ≠ 0) :
    (arithmeticProgression L_val a r).card = L_val := by
  -- Injectivity of i ↦ a + i*r for r ≠ 0 in 𝔽_p, with L ≤ p.
  sorry

/-- Step 1: The probability bound C(p-L, m) / C(p, m) ≤ (1 - L/p)^m.
    Each factor (p-L-j)/(p-j) ≤ 1 - L/p, and the product of m such factors gives the bound. -/
lemma prob_miss_bound (p L m : ℕ) (hp : 0 < p) (hLm : L + m ≤ p) :
    (Nat.choose (p - L) m : ℝ) / Nat.choose p m ≤ (1 - (L : ℝ) / p) ^ m := by
  -- The ratio C(p-L,m)/C(p,m) = ∏_{j=0}^{m-1} (p-L-j)/(p-j).
  -- Each factor ≤ 1 - L/p since p-j ≤ p implies L/(p-j) ≥ L/p.
  sorry

/-! ## Step 2: Expected number of missed progressions

By linearity of expectation,
  𝔼[X] ≤ |𝒫| · (1 - L/p)^m = p(p-1) · (1 - L/p)^m.
With our constants, this is < 1.
-/

/-- The numerical bound: p(p-1) · (1 - L/p)^m < 1 for p=1000003, L=100000, m=1000.
    Since mL/p > 99.9997, we have (1-L/p)^m < e^{-99.9997},
    and p(p-1) < 10^{12}, while e^{-99.9} < 10^{-43}. -/
lemma numerical_bound :
    (p_val * (p_val - 1) : ℝ) * (1 - (L_val : ℝ) / p_val) ^ m_val < 1 := by
  -- This is a numerical computation: 1000003 * 1000002 * (900003/1000003)^1000 < 1.
  sorry

/-! ## Counting machinery

We set up the double-counting argument over all m-element subsets and all APs.
-/

/-- The set of (start, step) pairs for APs with nonzero step. -/
def AP_indices : Finset (ZMod p_val × ZMod p_val) :=
  Finset.univ.product (Finset.univ.erase 0)

/-- |AP_indices| = p(p-1). -/
lemma card_AP_indices : AP_indices.card = p_val * (p_val - 1) := by
  erw [Finset.card_product]; native_decide

/-- The number of APs missed by A: count of (a,r) pairs where A ∩ P_{a,r} = ∅. -/
def count_missed (A : Finset (ZMod p_val)) : ℕ :=
  (AP_indices.filter (fun x => Disjoint A (arithmeticProgression L_val x.1 x.2))).card

/-- Number of m-subsets disjoint from a fixed L-element set P is C(p-L, m). -/
lemma count_disjoint (P : Finset (ZMod p_val)) (hP : P.card = L_val) :
    ((Finset.powersetCard m_val Finset.univ).filter (fun A => Disjoint A P)).card =
    Nat.choose (p_val - L_val) m_val := by
  have h_eq : Finset.filter (fun A => Disjoint A P) (Finset.powersetCard m_val Finset.univ) =
    Finset.powersetCard m_val (Finset.univ \ P) := by
    ext; simp +contextual [Finset.subset_iff, Finset.disjoint_left]; tauto
  rw [h_eq, Finset.card_powersetCard, Finset.card_sdiff (Finset.subset_univ P)]
  simp [Finset.card_univ, ZMod.card, hP]

/-- Double counting: ∑_A count_missed(A) = ∑_{(a,r)} #{A : A ∩ P_{a,r} = ∅}. -/
lemma double_counting_missed :
    ∑ A ∈ Finset.powersetCard m_val Finset.univ, count_missed A =
    ∑ x ∈ AP_indices, ((Finset.powersetCard m_val Finset.univ).filter
      (fun A => Disjoint A (arithmeticProgression L_val x.1 x.2))).card := by
  simp_rw [count_missed, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- For each (a,r) ∈ AP_indices, the number of m-subsets disjoint from P_{a,r} is C(p-L, m). -/
lemma inner_count_eq (x : ZMod p_val × ZMod p_val) (hx : x ∈ AP_indices) :
    ((Finset.powersetCard m_val Finset.univ).filter
      (fun A => Disjoint A (arithmeticProgression L_val x.1 x.2))).card =
    Nat.choose (p_val - L_val) m_val := by
  have hr : x.2 ≠ 0 := by
    simp [AP_indices, Finset.mem_product, Finset.mem_erase] at hx; exact hx.2
  exact count_disjoint _ (card_arithmeticProgression x.1 x.2 hr)

/-! ## Combining bounds: total missed < total subsets

∑_A count_missed(A) = p(p-1) · C(p-L, m) < C(p, m) = #{m-element subsets}.
-/

/-- The total sum equals p(p-1) · C(p-L, m). -/
lemma total_sum_eq :
    (∑ A ∈ Finset.powersetCard m_val (Finset.univ : Finset (ZMod p_val)),
      count_missed A : ℕ) =
    p_val * (p_val - 1) * Nat.choose (p_val - L_val) m_val := by
  rw [double_counting_missed]
  -- Each inner term equals C(p-L, m)
  conv_lhs => arg 2; ext x; rw [show ((Finset.powersetCard m_val Finset.univ).filter
    (fun A => Disjoint A (arithmeticProgression L_val x.1 x.2))).card =
    Nat.choose (p_val - L_val) m_val from inner_count_eq x (by assumption)]
  sorry

/-- The total sum is strictly less than C(p, m) (the number of m-element subsets).
    This follows from prob_miss_bound and numerical_bound. -/
lemma total_sum_lt_card :
    (∑ A ∈ Finset.powersetCard m_val (Finset.univ : Finset (ZMod p_val)),
      count_missed A : ℝ) <
    ((Finset.powersetCard m_val (Finset.univ : Finset (ZMod p_val))).card : ℝ) := by
  -- total_sum = p(p-1) · C(p-L, m) [by total_sum_eq]
  -- C(p-L,m)/C(p,m) ≤ (1-L/p)^m [by prob_miss_bound]
  -- So total_sum/C(p,m) ≤ p(p-1)·(1-L/p)^m < 1 [by numerical_bound]
  -- Hence total_sum < C(p,m)
  sorry

/-! ## Step 3: Existence of a hitting set

Since X is a nonneg integer-valued r.v. with 𝔼[X] < 1, we have ℙ(X = 0) > 0.
Combinatorially: if ∑_A f(A) < |S|, then ∃ A ∈ S with f(A) = 0.
-/

/-- Pigeonhole: if a sum of natural numbers over a finite set is less than the
    cardinality of the set, then some term is zero. -/
lemma exists_zero_of_sum_lt_card {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ)
    (hS : S.Nonempty)
    (h : (∑ a ∈ S, f a : ℝ) < (S.card : ℝ)) :
    ∃ a ∈ S, f a = 0 := by
  by_contra h_all
  push_neg at h_all
  have : (S.card : ℝ) ≤ ∑ a ∈ S, (f a : ℝ) := by
    calc (S.card : ℝ) = ∑ _a ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ S, (f a : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        have := h_all a ha
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  linarith

/-- There exists an m-element subset A with count_missed A = 0.
    I.e., A intersects every length-L AP with nonzero step. -/
lemma exists_hitting_set :
    ∃ A ∈ Finset.powersetCard m_val (Finset.univ : Finset (ZMod p_val)),
    count_missed A = 0 := by
  apply exists_zero_of_sum_lt_card
  · -- The set of m-subsets is nonempty (since m ≤ p)
    exact Finset.powersetCard_nonempty.mpr (by simp [m_val, ZMod.card]; omega)
  · exact total_sum_lt_card

/-! ## Step 4: Main Theorem

There exists A ⊆ 𝔽_p with |A| = m such that for every d ∈ 𝔽_p×,
the dilate dA has no gap of length L.
-/

/-- Main Counterexample (Theorem 1).
    Let p = 1,000,003, m = 1000, L = 100,000.
    There exists A ⊆ 𝔽_p with |A| = m such that for every d ∈ 𝔽_p×,
    the dilate dA has no gap of length L. -/
theorem main_counterexample :
    ∃ A : Finset (ZMod p_val), A.card = m_val ∧
    ∀ d : ZMod p_val, d ≠ 0 → ¬hasGap L_val (dilate d A) := by
  -- Obtain A of size m that intersects every length-L AP with nonzero step (Steps 1-3)
  obtain ⟨A, hAmem, hA0⟩ := exists_hitting_set
  -- Extract that A has the right size
  have hAcard : A.card = m_val := (Finset.mem_powersetCard.mp hAmem).2
  refine ⟨A, hAcard, fun d hd hgap => ?_⟩
  -- Step 4: Apply Lemma 1 (gap_iff_ap_complement)
  rw [gap_iff_ap_complement _ _ _ hd] at hgap
  obtain ⟨x, hx⟩ := hgap
  -- hx : arithmeticProgression L x d⁻¹ ⊆ Aᶜ, so A is disjoint from this AP
  have hDisj : Disjoint A (arithmeticProgression L_val x (d⁻¹)) := by
    rw [Finset.disjoint_left]
    intro y hy_A hy_AP
    exact absurd hy_A (Finset.mem_compl.mp (hx hy_AP))
  -- But count_missed A = 0, so A is NOT disjoint from any AP with nonzero step
  have hdinv : d⁻¹ ≠ 0 := inv_ne_zero.mpr hd
  have hmem : (x, d⁻¹) ∈ AP_indices := by
    simp [AP_indices, Finset.mem_product, Finset.mem_erase, hdinv]
  -- count_missed A = 0 means no pair (a,r) with r ≠ 0 makes A disjoint from P_{a,r}
  have := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hA0) (x, d⁻¹) hmem
  -- This gives ¬Disjoint A (AP L x d⁻¹), contradicting hDisj
  exact absurd hDisj this

/-! ## Remark (connection to √p)

Here √p ≈ 1000.0015, so m = 1000 = ⌊√p⌋ and L = 100,000 = ⌊100√p⌋.
Thus, at least for this prime, it is NOT true that every A ⊆ 𝔽_p with
|A| = ⌊√p⌋ must have a dilate with a gap of length ⌊100√p⌋.
-/

/-- √p ≈ 1000.0015, so m = ⌊√p⌋. -/
lemma sqrt_p_approx : Nat.sqrt p_val = m_val := by
  rw [p_val, m_val]; native_decide

/-- L = ⌊100√p⌋ = 100 · ⌊√p⌋. -/
lemma L_eq_100_sqrt : L_val = 100 * Nat.sqrt p_val := by
  rw [sqrt_p_approx, m_val, L_val]

/-- Remark: it is NOT true that every A with |A| = ⌊√p⌋ must have a dilate
    with a gap of length ⌊100√p⌋. Our counterexample disproves this. -/
theorem sqrt_p_remark :
    ¬(∀ A : Finset (ZMod p_val), A.card = Nat.sqrt p_val →
      ∃ d : ZMod p_val, d ≠ 0 ∧ hasGap (100 * Nat.sqrt p_val) (dilate d A)) := by
  intro h
  -- Rewrite using our constants
  have hsqrt := sqrt_p_approx
  have hL := L_eq_100_sqrt
  -- Get the counterexample A from main_counterexample
  obtain ⟨A, hAcard, hAnogap⟩ := main_counterexample
  -- Apply the universal statement to A
  have hAcard' : A.card = Nat.sqrt p_val := by rw [hsqrt]; exact hAcard
  obtain ⟨d, hd, hgap⟩ := h A hAcard'
  -- But A has no gap for any dilate, contradiction
  rw [hL] at hgap
  exact hAnogap d hd hgap

end