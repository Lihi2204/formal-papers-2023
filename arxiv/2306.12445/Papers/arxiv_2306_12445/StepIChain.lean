module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Lichman, Michał Pawlikowski, Szymon
   Smolarek, Jarosław Swaczyna, "Free group of Hamel functions", arXiv:2306.12445,
   https://arxiv.org/abs/2306.12445. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12445.PartialWord

/-!
# Step I Chain Coordinates and Path Classification (`main.tex:171-204`)

This module constructs the $\mathbb{Q}$-linearly independent $z$-chain $(z_0, \dots, z_s)$ and
$r$-chain $(r_0, \dots, r_s)$ used in **Step I** (`main.tex:171-196`) of Theorem 1, proves the
enlarged partial-bijection well-definedness (`stepIFamily`), and
establishes the deterministic forward/backward path classification for reduced words traversing
the enlarged family.
-/

@[expose] public section

noncomputable section

open Cardinal Function Module Set Submodule

namespace Papers.arxiv_2306_12445

/-! ### Helper Lemmas on Reduced Lists -/

theorem isReduced_getElem {ι : Type*} {S : List (ι × Bool)} (hred : FreeGroup.IsReduced S) :
    ∀ (i : ℕ) (hi : i + 1 < S.length),
      (S[i]'((Nat.lt_succ_self i).trans hi)).1 = (S[i + 1]'hi).1 →
        (S[i]'((Nat.lt_succ_self i).trans hi)).2 = (S[i + 1]'hi).2 := by
  induction S with
  | nil =>
    intro i hi
    simp at hi
  | cons a tl ih =>
    intro i hi
    cases tl with
    | nil =>
      simp at hi
    | cons b rest =>
      rw [FreeGroup.isReduced_cons_cons] at hred
      cases i with
      | zero => exact hred.1
      | succ j =>
        exact ih hred.2 j (Nat.lt_of_succ_lt_succ hi)

theorem getElem_ne_invLetter_succ {ι : Type*} {S : List (ι × Bool)} (hred : FreeGroup.IsReduced S)
    (i : ℕ) (hi : i + 1 < S.length) :
    S[i]'((Nat.lt_succ_self i).trans hi) ≠ invLetter (S[i + 1]'hi) := by
  intro heq
  have h1 : (S[i]'((Nat.lt_succ_self i).trans hi)).1 = (S[i + 1]'hi).1 := by
    simpa using congrArg Prod.fst heq
  have h2 : (S[i]'((Nat.lt_succ_self i).trans hi)).2 = !(S[i + 1]'hi).2 := by
    simpa using congrArg Prod.snd heq
  have hsame := isReduced_getElem hred i hi h1
  rw [hsame] at h2
  cases (S[i + 1]'hi).2 <;> simp at h2

/-! ### Coordinate Algebra of the $z$-Chain and $r$-Chain (`main.tex:171-178`) -/

/-- Basis-coordinate index in `Fin (2 * s)` assigned to the $k$-th $z$-chain vertex
(`main.tex:174`). -/
def zIdx (s : ℕ) (hs : 0 < s) (k : Fin (s + 1)) : Fin (2 * s) :=
  if hk : k.1 < s then ⟨k.1, by omega⟩ else ⟨2 * s - 1, by omega⟩

@[simp]
theorem zIdx_val (s : ℕ) (hs : 0 < s) (k : Fin (s + 1)) :
    (zIdx s hs k).1 = if k.1 < s then k.1 else 2 * s - 1 := by
  dsimp only [zIdx]
  split_ifs <;> rfl

/-- Standard basis indicator vector for the $k$-th $z$-chain vertex over `b : Fin (2 * s) → ℝ`. -/
def zVec (s : ℕ) (hs : 0 < s) (k : Fin (s + 1)) (i : Fin (2 * s)) : ℚ :=
  if i = zIdx s hs k then 1 else 0

/-- The $k$-th $z$-chain point $z_k \in \mathbb{R}$ (`main.tex:174-175`). -/
def zPt (s : ℕ) (hs : 0 < s) (b : Fin (2 * s) → ℝ) (k : Fin (s + 1)) : ℝ :=
  b (zIdx s hs k)

/-- Affine offset ($x_0$ at $k = s$, and $0$ for $k < s$) of the $k$-th $r$-chain point
(`main.tex:176-177`). -/
def rBase (s : ℕ) (x₀ : ℝ) (k : Fin (s + 1)) : ℝ :=
  if k.1 = s then x₀ else 0

/-- Basis-coordinate index in `Fin (2 * s)` assigned to the $k$-th $r$-chain vertex
(`main.tex:176`). -/
def rIdx (s : ℕ) (hs : 0 < s) (k : Fin (s + 1)) : Fin (2 * s) :=
  if k.1 = 0 then ⟨0, by omega⟩
  else if hk : k.1 < s then ⟨s - 1 + k.1, by omega⟩
  else ⟨2 * s - 1, by omega⟩

@[simp]
theorem rIdx_val (s : ℕ) (hs : 0 < s) (k : Fin (s + 1)) :
    (rIdx s hs k).1 =
      if k.1 = 0 then 0 else if k.1 < s then s - 1 + k.1 else 2 * s - 1 := by
  dsimp only [rIdx]
  split_ifs <;> rfl

/-- Sign coefficient ($-1$ at endpoints $k \in \{0, s\}$, $+1$ at interior indices) of $r_k$. -/
def rSign (s : ℕ) (k : Fin (s + 1)) : ℚ :=
  if k.1 = 0 ∨ k.1 = s then -1 else 1

/-- Coordinate vector of $r_k - \mathrm{rBase}(k)$ over `b : Fin (2 * s) → ℝ`. -/
def rVec (s : ℕ) (hs : 0 < s) (k : Fin (s + 1)) (i : Fin (2 * s)) : ℚ :=
  if i = rIdx s hs k then rSign s k else 0

/-- The $k$-th $r$-chain point $r_k \in \mathbb{R}$ (`main.tex:176-177`), satisfying $z_0 + r_0 = 0$
and $z_s + r_s = x_0$. -/
def rPt (s : ℕ) (hs : 0 < s) (x₀ : ℝ) (b : Fin (2 * s) → ℝ) (k : Fin (s + 1)) : ℝ :=
  rBase s x₀ k + rSign s k • b (rIdx s hs k)

theorem zIdx_injective {s : ℕ} (hs : 0 < s) : Injective (zIdx s hs) := by
  intro j k hjk
  have hval : (zIdx s hs j).1 = (zIdx s hs k).1 := congrArg Fin.val hjk
  rw [zIdx_val, zIdx_val] at hval
  split_ifs at hval <;> exact Fin.ext (by omega)

theorem rIdx_injective {s : ℕ} (hs : 0 < s) : Injective (rIdx s hs) := by
  intro j k hjk
  have hval : (rIdx s hs j).1 = (rIdx s hs k).1 := congrArg Fin.val hjk
  rw [rIdx_val, rIdx_val] at hval
  split_ifs at hval <;> exact Fin.ext (by omega)

theorem rSign_ne_zero {s : ℕ} (k : Fin (s + 1)) : rSign s k ≠ 0 := by
  simp only [rSign]
  split_ifs <;> norm_num

theorem zPt_eq_sum {s : ℕ} (hs : 0 < s) (b : Fin (2 * s) → ℝ) (k : Fin (s + 1)) :
    zPt s hs b k = ∑ i : Fin (2 * s), zVec s hs k i • b i := by
  simp [zPt, zVec]

theorem zPt_eq_b_of_lt {s : ℕ} (hs : 0 < s) (b : Fin (2 * s) → ℝ) (m : Fin (s + 1))
    (hm : m.1 < s) : zPt s hs b m = b ⟨m.1, by omega⟩ := by
  have hzm : zIdx s hs m = ⟨m.1, by omega⟩ := Fin.ext (by simp [hm])
  simp [zPt, hzm]

theorem rPt_eq_b_of_mid {s : ℕ} (hs : 0 < s) (x₀ : ℝ) (b : Fin (2 * s) → ℝ)
    (m : Fin (s + 1)) (h0 : 0 < m.1) (hm : m.1 < s) :
    rPt s hs x₀ b m = b ⟨s - 1 + m.1, by omega⟩ := by
  have hne0 : m.1 ≠ 0 := by omega
  have hnes : m.1 ≠ s := by omega
  have hnot : ¬ (m.1 = 0 ∨ m.1 = s) := by omega
  have hrm : rIdx s hs m = ⟨s - 1 + m.1, by omega⟩ := Fin.ext (by simp [hne0, hm])
  have hbm : rBase s x₀ m = 0 := by simp [rBase, hnes]
  have hsm : rSign s m = 1 := by dsimp only [rSign]; split_ifs; rfl
  simp [rPt, hrm, hbm, hsm]

theorem rPt_eq_base_add_sum {s : ℕ} (hs : 0 < s) (x₀ : ℝ) (b : Fin (2 * s) → ℝ)
    (k : Fin (s + 1)) :
    rPt s hs x₀ b k = rBase s x₀ k + ∑ i : Fin (2 * s), rVec s hs k i • b i := by
  simp [rPt, rVec]

theorem rBase_mem_span {C : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ C) {s : ℕ} (k : Fin (s + 1)) :
    rBase s x₀ k ∈ span ℚ C := by
  simp only [rBase]
  split_ifs
  · exact subset_span hx₀
  · exact Submodule.zero_mem _

theorem zPt_zero_add_rPt_zero {s : ℕ} (hs : 0 < s) (x₀ : ℝ) (b : Fin (2 * s) → ℝ) :
    zPt s hs b 0 + rPt s hs x₀ b 0 = 0 := by
  have hz0 : zIdx s hs 0 = ⟨0, by omega⟩ := Fin.ext (by simp [hs])
  have hr0 : rIdx s hs 0 = ⟨0, by omega⟩ := Fin.ext (by simp)
  have hb0 : rBase s x₀ 0 = 0 := by simp [rBase, hs.ne]
  have hs0 : rSign s 0 = -1 := by simp [rSign]
  rw [zPt, rPt, hz0, hr0, hb0, hs0]
  simp

theorem zPt_last_add_rPt_last {s : ℕ} (hs : 0 < s) (x₀ : ℝ) (b : Fin (2 * s) → ℝ) :
    zPt s hs b (Fin.last s) + rPt s hs x₀ b (Fin.last s) = x₀ := by
  have hzs : zIdx s hs (Fin.last s) = ⟨2 * s - 1, by omega⟩ := Fin.ext (by simp)
  have hrs : rIdx s hs (Fin.last s) = ⟨2 * s - 1, by omega⟩ := Fin.ext (by simp [hs.ne'])
  have hbs : rBase s x₀ (Fin.last s) = x₀ := by simp [rBase]
  have hss : rSign s (Fin.last s) = -1 := by simp [rSign]
  rw [zPt, rPt, hzs, hrs, hbs, hss]
  simp

/-- Projection lemma: any relation `c₀ + ∑ i, w i • b i = 0` with `c₀ ∈ span ℚ C` forces
`c₀ = 0` and `w = 0`. -/
theorem coord_eq_zero_of_span_add_sum {C : Set ℝ} {k : ℕ} {b : Fin k → ℝ}
    (hli : LinearIndependent ℚ b) (hdisj : Disjoint (span ℚ C) (span ℚ (range b)))
    {c₀ : ℝ} (hc₀ : c₀ ∈ span ℚ C) {w : Fin k → ℚ}
    (hsum : c₀ + ∑ i : Fin k, w i • b i = 0) :
    c₀ = 0 ∧ ∀ i : Fin k, w i = 0 := by
  have hcomb_in_C : ∑ i : Fin k, w i • b i ∈ span ℚ C := by
    rw [eq_neg_of_add_eq_zero_right hsum]
    exact Submodule.neg_mem _ hc₀
  have hcomb_in_b : ∑ i : Fin k, w i • b i ∈ span ℚ (range b) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span (mem_range_self i))
  have hcomb_zero : ∑ i : Fin k, w i • b i = 0 :=
    hdisj.le_bot ⟨hcomb_in_C, hcomb_in_b⟩
  have hw : ∀ i : Fin k, w i = 0 := Fintype.linearIndependent_iff.mp hli w hcomb_zero
  have hc₀_zero : c₀ = 0 := by simpa [hcomb_zero] using hsum
  exact ⟨hc₀_zero, hw⟩

theorem zPt_notMem {C : Set ℝ} {s : ℕ} (hs : 0 < s) {b : Fin (2 * s) → ℝ}
    (hli : LinearIndependent ℚ b) (hdisj : Disjoint (span ℚ C) (span ℚ (range b)))
    (k : Fin (s + 1)) : zPt s hs b k ∉ C := by
  intro hkC
  have hsum : (-zPt s hs b k) + ∑ i : Fin (2 * s), zVec s hs k i • b i = 0 := by
    rw [← zPt_eq_sum]
    ring
  have hw := (coord_eq_zero_of_span_add_sum hli hdisj
    (Submodule.neg_mem _ (subset_span hkC)) hsum).2 (zIdx s hs k)
  simp [zVec] at hw

theorem rPt_notMem {C : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ C) {s : ℕ} (hs : 0 < s)
    {b : Fin (2 * s) → ℝ} (hli : LinearIndependent ℚ b)
    (hdisj : Disjoint (span ℚ C) (span ℚ (range b))) (k : Fin (s + 1)) :
    rPt s hs x₀ b k ∉ C := by
  intro hkC
  have hbase : rBase s x₀ k - rPt s hs x₀ b k ∈ span ℚ C :=
    Submodule.sub_mem _ (rBase_mem_span hx₀ k) (subset_span hkC)
  have hsum : (rBase s x₀ k - rPt s hs x₀ b k) + ∑ i : Fin (2 * s), rVec s hs k i • b i = 0 := by
    rw [rPt_eq_base_add_sum]
    ring
  have hw := (coord_eq_zero_of_span_add_sum hli hdisj hbase hsum).2 (rIdx s hs k)
  simp only [rVec, ↓reduceIte] at hw
  exact rSign_ne_zero k hw

theorem zPt_injective {C : Set ℝ} {s : ℕ} (hs : 0 < s) {b : Fin (2 * s) → ℝ}
    (hli : LinearIndependent ℚ b) (_hdisj : Disjoint (span ℚ C) (span ℚ (range b))) :
    Injective (zPt s hs b) := fun _ _ hjk =>
  zIdx_injective hs (hli.injective hjk)

theorem rPt_injective {C : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ C) {s : ℕ} (hs : 0 < s)
    {b : Fin (2 * s) → ℝ} (hli : LinearIndependent ℚ b)
    (hdisj : Disjoint (span ℚ C) (span ℚ (range b))) :
    Injective (rPt s hs x₀ b) := by
  intro j k hjk
  have hbase : rBase s x₀ j - rBase s x₀ k ∈ span ℚ C :=
    Submodule.sub_mem _ (rBase_mem_span hx₀ j) (rBase_mem_span hx₀ k)
  have hsum : (rBase s x₀ j - rBase s x₀ k) +
      ∑ i : Fin (2 * s), (rVec s hs j i - rVec s hs k i) • b i = 0 := by
    have hsub : rPt s hs x₀ b j - rPt s hs x₀ b k = 0 := sub_eq_zero.mpr hjk
    rw [rPt_eq_base_add_sum, rPt_eq_base_add_sum] at hsub
    have hdiff : ∑ i : Fin (2 * s), (rVec s hs j i - rVec s hs k i) • b i =
        ∑ i : Fin (2 * s), rVec s hs j i • b i - ∑ i : Fin (2 * s), rVec s hs k i • b i := by
      simp [sub_smul, Finset.sum_sub_distrib]
    rw [hdiff]
    linarith
  have hw := (coord_eq_zero_of_span_add_sum hli hdisj hbase hsum).2 (rIdx s hs j)
  by_contra hne
  have hidx_ne : rIdx s hs j ≠ rIdx s hs k := fun h => hne (rIdx_injective hs h)
  simp only [rVec, ↓reduceIte, hidx_ne, sub_zero] at hw
  exact rSign_ne_zero j hw

theorem zPt_ne_rPt {C : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ C) {s : ℕ} (hs : 0 < s)
    {b : Fin (2 * s) → ℝ} (hli : LinearIndependent ℚ b)
    (hdisj : Disjoint (span ℚ C) (span ℚ (range b))) (j k : Fin (s + 1)) :
    zPt s hs b j ≠ rPt s hs x₀ b k := by
  intro hjk
  have hbase : -rBase s x₀ k ∈ span ℚ C := Submodule.neg_mem _ (rBase_mem_span hx₀ k)
  have hsum : (-rBase s x₀ k) +
      ∑ i : Fin (2 * s), (zVec s hs j i - rVec s hs k i) • b i = 0 := by
    have hsub : zPt s hs b j - rPt s hs x₀ b k = 0 := sub_eq_zero.mpr hjk
    rw [zPt_eq_sum, rPt_eq_base_add_sum] at hsub
    have hdiff : ∑ i : Fin (2 * s), (zVec s hs j i - rVec s hs k i) • b i =
        ∑ i : Fin (2 * s), zVec s hs j i • b i - ∑ i : Fin (2 * s), rVec s hs k i • b i := by
      simp [sub_smul, Finset.sum_sub_distrib]
    rw [hdiff]
    linarith
  have hw := (coord_eq_zero_of_span_add_sum hli hdisj hbase hsum).2 (rIdx s hs k)
  simp only [rVec, ↓reduceIte, zVec] at hw
  by_cases h0s : k.1 = 0 ∨ k.1 = s
  · have hrs : rSign s k = -1 := by dsimp only [rSign]; split_ifs; rfl
    rw [hrs] at hw
    split_ifs at hw <;> norm_num at hw
  · have hrs : rSign s k = 1 := by dsimp only [rSign]; split_ifs; rfl
    have hne_idx : rIdx s hs k ≠ zIdx s hs j := by
      intro heq
      have hv : (rIdx s hs k).1 = (zIdx s hs j).1 := congrArg Fin.val heq
      rw [rIdx_val, zIdx_val] at hv
      split_ifs at hv <;> omega
    simp [hrs, hne_idx] at hw

/-- Linear combination of `zPt` and `rPt` written as `base + ∑ i, coord i • b i`. -/
theorem sum_zPt_add_sum_rPt_eq {s : ℕ} (hs : 0 < s) (x₀ : ℝ) (b : Fin (2 * s) → ℝ)
    (μ ν : Fin (s + 1) → ℚ) :
    (∑ k : Fin (s + 1), μ k • zPt s hs b k) + (∑ k : Fin (s + 1), ν k • rPt s hs x₀ b k) =
      (ν (Fin.last s) • x₀) +
      ∑ i : Fin (2 * s),
        (∑ k : Fin (s + 1), (μ k * zVec s hs k i + ν k * rVec s hs k i)) • b i := by
  have hz : ∑ k : Fin (s + 1), μ k • zPt s hs b k =
      ∑ i : Fin (2 * s), (∑ k : Fin (s + 1), μ k * zVec s hs k i) • b i := by
    simp_rw [zPt_eq_sum, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    induction (Finset.univ : Finset (Fin (s + 1))) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_smul]
  have hr : ∑ k : Fin (s + 1), ν k • rPt s hs x₀ b k =
      (ν (Fin.last s) • x₀) +
      ∑ i : Fin (2 * s), (∑ k : Fin (s + 1), ν k * rVec s hs k i) • b i := by
    simp_rw [rPt_eq_base_add_sum, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    congr 1
    · have hbase_sum : ∑ k : Fin (s + 1), ν k • rBase s x₀ k =
          ∑ k : Fin (s + 1), if k = Fin.last s then ν k • x₀ else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [rBase]
        by_cases hk : k.1 = s
        · have hkl : k = Fin.last s := Fin.ext hk
          simp [hkl]
        · have hkl : k ≠ Fin.last s := fun h => hk (congrArg Fin.val h)
          simp [hk, hkl]
      rw [hbase_sum]
      simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      induction (Finset.univ : Finset (Fin (s + 1))) using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_smul]
  rw [hz, hr, ← add_assoc, add_comm _ (ν (Fin.last s) • x₀), add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul, Finset.sum_add_distrib]

theorem extract_coord_zero {s : ℕ} (hs : 0 < s) {μ ν : Fin (s + 1) → ℚ}
    (hw : ∀ i : Fin (2 * s),
      ∑ k : Fin (s + 1), (μ k * zVec s hs k i + ν k * rVec s hs k i) = 0) :
    μ 0 = ν 0 ∧ μ (Fin.last s) = ν (Fin.last s) ∧
      ∀ k : Fin (s + 1), 0 < k.1 → k.1 < s → μ k = 0 ∧ ν k = 0 := by
  have h0 : μ 0 = ν 0 := by
    have hi := hw ⟨0, by omega⟩
    have heq : ∀ k : Fin (s + 1),
        μ k * zVec s hs k ⟨0, by omega⟩ + ν k * rVec s hs k ⟨0, by omega⟩ =
        if k = 0 then μ 0 - ν 0 else 0 := by
      intro k
      by_cases hk0 : k = 0
      · subst hk0
        have hz0 : zIdx s hs 0 = ⟨0, by omega⟩ := Fin.ext (by simp [hs])
        have hr0 : rIdx s hs 0 = ⟨0, by omega⟩ := Fin.ext (by simp)
        have hs0 : rSign s 0 = -1 := by simp [rSign]
        simp [zVec, rVec, hz0, hr0, hs0]
        ring
      · have hk_val : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        have hz0 : (⟨0, by omega⟩ : Fin (2 * s)) ≠ zIdx s hs k := by
          intro h
          have hv := congrArg Fin.val h
          rw [zIdx_val] at hv
          dsimp at hv
          split_ifs at hv <;> omega
        have hr0 : (⟨0, by omega⟩ : Fin (2 * s)) ≠ rIdx s hs k := by
          intro h
          have hv := congrArg Fin.val h
          rw [rIdx_val] at hv
          dsimp at hv
          split_ifs at hv <;> omega
        simp [hk0, zVec, rVec, hz0, hr0]
    simp_rw [heq] at hi
    simp at hi
    linarith
  have hlast : μ (Fin.last s) = ν (Fin.last s) := by
    have hi := hw ⟨2 * s - 1, by omega⟩
    have heq : ∀ k : Fin (s + 1),
        μ k * zVec s hs k ⟨2 * s - 1, by omega⟩ +
        ν k * rVec s hs k ⟨2 * s - 1, by omega⟩ =
        if k = Fin.last s then μ (Fin.last s) - ν (Fin.last s) else 0 := by
      intro k
      by_cases hkl : k = Fin.last s
      · subst hkl
        have hzs : zIdx s hs (Fin.last s) = ⟨2 * s - 1, by omega⟩ := Fin.ext (by simp)
        have hrs : rIdx s hs (Fin.last s) = ⟨2 * s - 1, by omega⟩ := Fin.ext (by simp [hs.ne'])
        have hss : rSign s (Fin.last s) = -1 := by simp [rSign]
        simp [zVec, rVec, hzs, hrs, hss]
        ring
      · have hk_lt : k.1 < s := by
          have hne : k.1 ≠ s := fun h => hkl (Fin.ext h)
          omega
        have hzs : (⟨2 * s - 1, by omega⟩ : Fin (2 * s)) ≠ zIdx s hs k := by
          intro h
          have hv := congrArg Fin.val h
          simp only [zIdx_val, hk_lt, ↓reduceIte] at hv
          omega
        have hrs : (⟨2 * s - 1, by omega⟩ : Fin (2 * s)) ≠ rIdx s hs k := by
          intro h
          have hv := congrArg Fin.val h
          rw [rIdx_val] at hv
          dsimp at hv
          split_ifs at hv <;> omega
        simp [hkl, zVec, rVec, hzs, hrs]
    simp_rw [heq] at hi
    simp at hi
    linarith
  refine ⟨h0, hlast, ?_⟩
  intro k hk_pos hk_lt
  constructor
  · have hi := hw ⟨k.1, by omega⟩
    have heq : ∀ j : Fin (s + 1),
        μ j * zVec s hs j ⟨k.1, by omega⟩ + ν j * rVec s hs j ⟨k.1, by omega⟩ =
        if j = k then μ k else 0 := by
      intro j
      have hr_ne : (⟨k.1, by omega⟩ : Fin (2 * s)) ≠ rIdx s hs j := by
        intro h
        have hv := congrArg Fin.val h
        rw [rIdx_val] at hv
        dsimp at hv
        split_ifs at hv <;> omega
      by_cases hjk : j = k
      · subst hjk
        have hzk : zIdx s hs j = ⟨j.1, by omega⟩ := Fin.ext (by simp [hk_lt])
        simp [zVec, rVec, hzk, hr_ne]
      · have hz_ne : (⟨k.1, by omega⟩ : Fin (2 * s)) ≠ zIdx s hs j := by
          intro h
          have hv := congrArg Fin.val h
          rw [zIdx_val] at hv
          dsimp at hv
          split_ifs at hv
          · exact hjk (Fin.ext hv.symm)
          · omega
        simp [hjk, zVec, rVec, hz_ne, hr_ne]
    simp_rw [heq] at hi
    simpa using hi
  · have hi := hw ⟨s - 1 + k.1, by omega⟩
    have heq : ∀ j : Fin (s + 1),
        μ j * zVec s hs j ⟨s - 1 + k.1, by omega⟩ +
        ν j * rVec s hs j ⟨s - 1 + k.1, by omega⟩ =
        if j = k then ν k else 0 := by
      intro j
      have hz_ne : (⟨s - 1 + k.1, by omega⟩ : Fin (2 * s)) ≠ zIdx s hs j := by
        intro h
        have hv := congrArg Fin.val h
        rw [zIdx_val] at hv
        dsimp at hv
        split_ifs at hv <;> omega
      by_cases hjk : j = k
      · subst hjk
        have hne0 : j.1 ≠ 0 := by omega
        have hne_s : ¬ (j.1 = 0 ∨ j.1 = s) := by omega
        have hrk : rIdx s hs j = ⟨s - 1 + j.1, by omega⟩ := Fin.ext (by simp [hne0, hk_lt])
        have hsk : rSign s j = 1 := by dsimp only [rSign]; split_ifs; rfl
        simp [zVec, rVec, hrk, hsk, hz_ne]
      · have hr_ne : (⟨s - 1 + k.1, by omega⟩ : Fin (2 * s)) ≠ rIdx s hs j := by
          intro h
          have hv := congrArg Fin.val h
          rw [rIdx_val] at hv
          dsimp at hv
          split_ifs at hv
          · omega
          · exact hjk (Fin.ext (by omega))
          · omega
        simp [hjk, zVec, rVec, hz_ne, hr_ne]
    simp_rw [heq] at hi
    simpa using hi

/-! ### Enlarged Graph Construction for Step I (`main.tex:189-196`) -/

/-- Directed graph pair added along the $t$-th step of $S_0$ for the $z$-chain (`main.tex:189`). -/
def zStepPair {ι : Type*} (S₀ : List (ι × Bool)) (hs : 0 < S₀.length)
    (b : Fin (2 * S₀.length) → ℝ) (t : Fin S₀.length) : ℝ × ℝ :=
  if (S₀[t.1]).2 then
    (zPt S₀.length hs b t.castSucc, zPt S₀.length hs b t.succ)
  else
    (zPt S₀.length hs b t.succ, zPt S₀.length hs b t.castSucc)

/-- Directed graph pair added along the $t$-th step of $S_0$ for the $r$-chain (`main.tex:189`). -/
def rStepPair {ι : Type*} (S₀ : List (ι × Bool)) (hs : 0 < S₀.length) (x₀ : ℝ)
    (b : Fin (2 * S₀.length) → ℝ) (t : Fin S₀.length) : ℝ × ℝ :=
  if (S₀[t.1]).2 then
    (rPt S₀.length hs x₀ b t.castSucc, rPt S₀.length hs x₀ b t.succ)
  else
    (rPt S₀.length hs x₀ b t.succ, rPt S₀.length hs x₀ b t.castSucc)

/-- Set of new $(z_i, z_{i+1})$ and $(r_i, r_{i+1})$ pairs adjoined to generator $\beta$ in Step I
(`main.tex:189-192`). -/
def stepINewGraph {ι : Type*} (S₀ : List (ι × Bool)) (hs : 0 < S₀.length) (x₀ : ℝ)
    (b : Fin (2 * S₀.length) → ℝ) (β : ι) : Set (ℝ × ℝ) :=
  {q | ∃ t : Fin S₀.length, (S₀[t.1]).1 = β ∧
    (q = zStepPair S₀ hs b t ∨ q = rStepPair S₀ hs x₀ b t)}

/-- Signed Step I graph for a signed letter `p : ι × Bool` (`f'_\beta` when `p.2 = true`, and
`(f'_\beta)^{-1}` when `p.2 = false`). -/
def stepISignedGraph {ι : Type*} (F : ι → PartialBij) (S₀ : List (ι × Bool))
    (hs : 0 < S₀.length) (x₀ : ℝ) (b : Fin (2 * S₀.length) → ℝ) (p : ι × Bool) : Set (ℝ × ℝ) :=
  if p.2 then
    (F p.1).graph ∪ stepINewGraph S₀ hs x₀ b p.1
  else
    Prod.swap '' ((F p.1).graph ∪ stepINewGraph S₀ hs x₀ b p.1)

theorem mem_stepISignedGraph_iff {ι : Type*} (F : ι → PartialBij) (S₀ : List (ι × Bool))
    (hs : 0 < S₀.length) (x₀ : ℝ) (b : Fin (2 * S₀.length) → ℝ) (p : ι × Bool) {u v : ℝ} :
    (u, v) ∈ stepISignedGraph F S₀ hs x₀ b p ↔
      (u, v) ∈ (stepBij F p).graph ∨
      (∃ t : Fin S₀.length, S₀[t.1] = p ∧
        ((u = zPt S₀.length hs b t.castSucc ∧ v = zPt S₀.length hs b t.succ) ∨
         (u = rPt S₀.length hs x₀ b t.castSucc ∧ v = rPt S₀.length hs x₀ b t.succ))) ∨
      (∃ t : Fin S₀.length, invLetter S₀[t.1] = p ∧
        ((u = zPt S₀.length hs b t.succ ∧ v = zPt S₀.length hs b t.castSucc) ∨
         (u = rPt S₀.length hs x₀ b t.succ ∧ v = rPt S₀.length hs x₀ b t.castSucc))) := by
  rcases p with ⟨β, (_ | _)⟩
  · simp only [stepISignedGraph, Bool.false_eq_true, ↓reduceIte, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq, mem_union, stepBij_false, PartialBij.mem_inv_graph]
    constructor
    · rintro ⟨a, d, hold | ⟨t, htβ, hzr⟩, rfl, rfl⟩
      · exact Or.inl hold
      · subst htβ
        cases hdir : (S₀[t.1]).2
        · refine Or.inr (Or.inl ⟨t, Prod.ext rfl hdir, ?_⟩)
          simp only [zStepPair, rStepPair, hdir, Bool.false_eq_true, ↓reduceIte,
            Prod.mk.injEq] at hzr
          rcases hzr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h2, h1⟩
          · exact Or.inr ⟨h2, h1⟩
        · refine Or.inr (Or.inr ⟨t, by rw [invLetter_def, hdir]; rfl, ?_⟩)
          simp only [zStepPair, rStepPair, hdir, ↓reduceIte, Prod.mk.injEq] at hzr
          rcases hzr with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h2, h1⟩
          · exact Or.inr ⟨h2, h1⟩
    · rintro (hold | ⟨t, htp, hzr⟩ | ⟨t, htp, hzr⟩)
      · exact ⟨v, u, Or.inl hold, rfl, rfl⟩
      · have htβ : (S₀[t.1]).1 = β := congrArg Prod.fst htp
        have hdir : (S₀[t.1]).2 = false := congrArg Prod.snd htp
        refine ⟨v, u, Or.inr ⟨t, htβ, ?_⟩, rfl, rfl⟩
        simp only [zStepPair, rStepPair, hdir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
        rcases hzr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · have htβ : (S₀[t.1]).1 = β := by simpa using congrArg Prod.fst htp
        have hdir : (S₀[t.1]).2 = true := by simpa using congrArg Prod.snd htp
        refine ⟨v, u, Or.inr ⟨t, htβ, ?_⟩, rfl, rfl⟩
        simp only [zStepPair, rStepPair, hdir, ↓reduceIte, Prod.mk.injEq]
        rcases hzr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  · simp only [stepISignedGraph, ↓reduceIte, mem_union, stepBij_true]
    constructor
    · rintro (hold | ⟨t, htβ, hzr⟩)
      · exact Or.inl hold
      · subst htβ
        cases hdir : (S₀[t.1]).2
        · refine Or.inr (Or.inr ⟨t, by rw [invLetter_def, hdir]; rfl, ?_⟩)
          simp only [zStepPair, rStepPair, hdir, Bool.false_eq_true, ↓reduceIte,
            Prod.mk.injEq] at hzr
          exact hzr
        · refine Or.inr (Or.inl ⟨t, Prod.ext rfl hdir, ?_⟩)
          simp only [zStepPair, rStepPair, hdir, ↓reduceIte, Prod.mk.injEq] at hzr
          exact hzr
    · rintro (hold | ⟨t, htp, hzr⟩ | ⟨t, htp, hzr⟩)
      · exact Or.inl hold
      · have htβ : (S₀[t.1]).1 = β := congrArg Prod.fst htp
        have hdir : (S₀[t.1]).2 = true := congrArg Prod.snd htp
        refine Or.inr ⟨t, htβ, ?_⟩
        simp only [zStepPair, rStepPair, hdir, ↓reduceIte, Prod.mk.injEq]
        exact hzr
      · have htβ : (S₀[t.1]).1 = β := by simpa using congrArg Prod.fst htp
        have hdir : (S₀[t.1]).2 = false := by simpa using congrArg Prod.snd htp
        refine Or.inr ⟨t, htβ, ?_⟩
        simp only [zStepPair, rStepPair, hdir, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
        exact hzr

theorem stepISignedGraph_right_unique {ι : Type*} (F : ι → PartialBij)
    (S₀ : List (ι × Bool)) (hs : 0 < S₀.length) (hred₀ : FreeGroup.IsReduced S₀) (x₀ : ℝ)
    {b : Fin (2 * S₀.length) → ℝ} (hli : LinearIndependent ℚ b)
    (hdisj : Disjoint (span ℚ (insert x₀ (familyCoords F))) (span ℚ (range b)))
    (p : ι × Bool) :
    ∀ ⦃u v₁ v₂ : ℝ⦄,
      (u, v₁) ∈ stepISignedGraph F S₀ hs x₀ b p →
      (u, v₂) ∈ stepISignedGraph F S₀ hs x₀ b p → v₁ = v₂ := by
  let C := insert x₀ (familyCoords F)
  have hx₀C : x₀ ∈ C := mem_insert x₀ _
  have hz_notC := fun k => zPt_notMem (C := C) hs hli hdisj k
  have hr_notC := fun k => rPt_notMem (C := C) hx₀C hs hli hdisj k
  have hz_inj := zPt_injective (C := C) hs hli hdisj
  have hr_inj := rPt_injective (C := C) hx₀C hs hli hdisj
  have hzr_ne := zPt_ne_rPt (C := C) hx₀C hs hli hdisj
  intro u v₁ v₂ h₁ h₂
  rw [mem_stepISignedGraph_iff] at h₁ h₂
  rcases h₁ with hold₁ | ⟨t₁, htp₁, ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩⟩ | ⟨t₁, htp₁, ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩⟩
  · have huC : u ∈ C := mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold₁).1
    rcases h₂ with hold₂ | ⟨t₂, _, ⟨hu₂, _⟩ | ⟨hu₂, _⟩⟩ | ⟨t₂, _, ⟨hu₂, _⟩ | ⟨hu₂, _⟩⟩
    · exact (stepBij F p).right_unique hold₁ hold₂
    · exact False.elim (hz_notC t₂.castSucc (hu₂ ▸ huC))
    · exact False.elim (hr_notC t₂.castSucc (hu₂ ▸ huC))
    · exact False.elim (hz_notC t₂.succ (hu₂ ▸ huC))
    · exact False.elim (hr_notC t₂.succ (hu₂ ▸ huC))
  · rcases h₂ with hold₂ | ⟨t₂, htp₂, ⟨hu₂, hv₂⟩ | ⟨hu₂, _⟩⟩ | ⟨t₂, htp₂, ⟨hu₂, _⟩ | ⟨hu₂, _⟩⟩
    · exact False.elim (hz_notC t₁.castSucc (hu₁ ▸
        mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold₂).1))
    · have ht : t₁ = t₂ := Fin.castSucc_inj.mp (hz_inj (hu₁.symm.trans hu₂))
      exact hv₁.trans (ht ▸ hv₂.symm)
    · exact False.elim (hzr_ne t₁.castSucc t₂.castSucc (hu₁.symm.trans hu₂))
    · have hidx : t₁.1 = t₂.1 + 1 := congrArg Fin.val (hz_inj (hu₁.symm.trans hu₂))
      have ht₂_lt : t₂.1 + 1 < S₀.length := hidx ▸ t₁.2
      have h_eq : invLetter S₀[t₂.1] = S₀[t₂.1 + 1]'ht₂_lt := by
        have hget : S₀[t₂.1 + 1]'ht₂_lt = S₀[t₁.1] := by congr 1; omega
        rw [hget, htp₁, htp₂]
      exact False.elim (getElem_ne_invLetter_succ hred₀ t₂.1 ht₂_lt
        (by simpa using congrArg invLetter h_eq))
    · exact False.elim (hzr_ne t₁.castSucc t₂.succ (hu₁.symm.trans hu₂))
  · rcases h₂ with hold₂ | ⟨t₂, htp₂, ⟨hu₂, _⟩ | ⟨hu₂, hv₂⟩⟩ | ⟨t₂, htp₂, ⟨hu₂, _⟩ | ⟨hu₂, _⟩⟩
    · exact False.elim (hr_notC t₁.castSucc (hu₁ ▸
        mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold₂).1))
    · exact False.elim (hzr_ne t₂.castSucc t₁.castSucc (hu₂.symm.trans hu₁))
    · have ht : t₁ = t₂ := Fin.castSucc_inj.mp (hr_inj (hu₁.symm.trans hu₂))
      exact hv₁.trans (ht ▸ hv₂.symm)
    · exact False.elim (hzr_ne t₂.succ t₁.castSucc (hu₂.symm.trans hu₁))
    · have hidx : t₁.1 = t₂.1 + 1 := congrArg Fin.val (hr_inj (hu₁.symm.trans hu₂))
      have ht₂_lt : t₂.1 + 1 < S₀.length := hidx ▸ t₁.2
      have h_eq : invLetter S₀[t₂.1] = S₀[t₂.1 + 1]'ht₂_lt := by
        have hget : S₀[t₂.1 + 1]'ht₂_lt = S₀[t₁.1] := by congr 1; omega
        rw [hget, htp₁, htp₂]
      exact False.elim (getElem_ne_invLetter_succ hred₀ t₂.1 ht₂_lt
        (by simpa using congrArg invLetter h_eq))
  · rcases h₂ with hold₂ | ⟨t₂, htp₂, ⟨hu₂, _⟩ | ⟨hu₂, _⟩⟩ | ⟨t₂, _, ⟨hu₂, hv₂⟩ | ⟨hu₂, _⟩⟩
    · exact False.elim (hz_notC t₁.succ (hu₁ ▸
        mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold₂).1))
    · have hidx : t₂.1 = t₁.1 + 1 := congrArg Fin.val (hz_inj (hu₂.symm.trans hu₁))
      have ht₁_lt : t₁.1 + 1 < S₀.length := hidx ▸ t₂.2
      have h_eq : invLetter S₀[t₁.1] = S₀[t₁.1 + 1]'ht₁_lt := by
        have hget : S₀[t₁.1 + 1]'ht₁_lt = S₀[t₂.1] := by congr 1; omega
        rw [hget, htp₂, htp₁]
      exact False.elim (getElem_ne_invLetter_succ hred₀ t₁.1 ht₁_lt
        (by simpa using congrArg invLetter h_eq))
    · exact False.elim (hzr_ne t₁.succ t₂.castSucc (hu₁.symm.trans hu₂))
    · have ht : t₁ = t₂ := Fin.succ_inj.mp (hz_inj (hu₁.symm.trans hu₂))
      exact hv₁.trans (ht ▸ hv₂.symm)
    · exact False.elim (hzr_ne t₁.succ t₂.succ (hu₁.symm.trans hu₂))
  · rcases h₂ with hold₂ | ⟨t₂, htp₂, ⟨hu₂, _⟩ | ⟨hu₂, _⟩⟩ | ⟨t₂, _, ⟨hu₂, _⟩ | ⟨hu₂, hv₂⟩⟩
    · exact False.elim (hr_notC t₁.succ (hu₁ ▸
        mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold₂).1))
    · exact False.elim (hzr_ne t₂.castSucc t₁.succ (hu₂.symm.trans hu₁))
    · have hidx : t₂.1 = t₁.1 + 1 := congrArg Fin.val (hr_inj (hu₂.symm.trans hu₁))
      have ht₁_lt : t₁.1 + 1 < S₀.length := hidx ▸ t₂.2
      have h_eq : invLetter S₀[t₁.1] = S₀[t₁.1 + 1]'ht₁_lt := by
        have hget : S₀[t₁.1 + 1]'ht₁_lt = S₀[t₂.1] := by congr 1; omega
        rw [hget, htp₂, htp₁]
      exact False.elim (getElem_ne_invLetter_succ hred₀ t₁.1 ht₁_lt
        (by simpa using congrArg invLetter h_eq))
    · exact False.elim (hzr_ne t₂.succ t₁.succ (hu₂.symm.trans hu₁))
    · have ht : t₁ = t₂ := Fin.succ_inj.mp (hr_inj (hu₁.symm.trans hu₂))
      exact hv₁.trans (ht ▸ hv₂.symm)

/-- Enlarged family `{}_\kappa f'_\beta` of one-to-one partial functions constructed in Step I
(`main.tex:189-196`). -/
def stepIFamily {ι : Type*} (F : ι → PartialBij) (S₀ : List (ι × Bool))
    (hs : 0 < S₀.length) (hred₀ : FreeGroup.IsReduced S₀) (x₀ : ℝ)
    {b : Fin (2 * S₀.length) → ℝ} (hli : LinearIndependent ℚ b)
    (hdisj : Disjoint (span ℚ (insert x₀ (familyCoords F))) (span ℚ (range b)))
    (β : ι) : PartialBij where
  graph := (F β).graph ∪ stepINewGraph S₀ hs x₀ b β
  right_unique := stepISignedGraph_right_unique F S₀ hs hred₀ x₀ hli hdisj (β, true)
  left_unique := by
    intro x₁ x₂ y h₁ h₂
    have hs₁ : (y, x₁) ∈ stepISignedGraph F S₀ hs x₀ b (β, false) := ⟨(x₁, y), h₁, rfl⟩
    have hs₂ : (y, x₂) ∈ stepISignedGraph F S₀ hs x₀ b (β, false) := ⟨(x₂, y), h₂, rfl⟩
    exact stepISignedGraph_right_unique F S₀ hs hred₀ x₀ hli hdisj (β, false) hs₁ hs₂

theorem stepBij_stepIFamily_graph {ι : Type*} (F : ι → PartialBij)
    (S₀ : List (ι × Bool)) (hs : 0 < S₀.length) (hred₀ : FreeGroup.IsReduced S₀) (x₀ : ℝ)
    {b : Fin (2 * S₀.length) → ℝ} (hli : LinearIndependent ℚ b)
    (hdisj : Disjoint (span ℚ (insert x₀ (familyCoords F))) (span ℚ (range b)))
    (p : ι × Bool) :
    (stepBij (stepIFamily F S₀ hs hred₀ x₀ hli hdisj) p).graph =
      stepISignedGraph F S₀ hs x₀ b p := by
  rcases p with ⟨β, (_ | _)⟩ <;> rfl

/-! ### Path Structure on `stepIFamily` -/

theorem hasPath_stepIFamily_partition {ι : Type*} (F : ι → PartialBij)
    (S₀ : List (ι × Bool)) (hs : 0 < S₀.length) (hred₀ : FreeGroup.IsReduced S₀) (x₀ : ℝ)
    {b : Fin (2 * S₀.length) → ℝ} (hli : LinearIndependent ℚ b)
    (hdisj : Disjoint (span ℚ (insert x₀ (familyCoords F))) (span ℚ (range b))) :
    ∀ (S : List (ι × Bool)) (u v : ℝ),
      HasPath (stepIFamily F S₀ hs hred₀ x₀ hli hdisj) S u v →
        HasPath F S u v ∨
        (∃ j k : Fin (S₀.length + 1),
          u = zPt S₀.length hs b j ∧ v = zPt S₀.length hs b k) ∨
        (∃ j k : Fin (S₀.length + 1),
          u = rPt S₀.length hs x₀ b j ∧ v = rPt S₀.length hs x₀ b k) := by
  let C := insert x₀ (familyCoords F)
  have hx₀C : x₀ ∈ C := mem_insert x₀ _
  have hz_notC := fun k => zPt_notMem (C := C) hs hli hdisj k
  have hr_notC := fun k => rPt_notMem (C := C) hx₀C hs hli hdisj k
  have hzr_ne := zPt_ne_rPt (C := C) hx₀C hs hli hdisj
  intro S
  induction S with
  | nil =>
    intro u v huv
    exact Or.inl huv
  | cons p tl ih =>
    intro u v ⟨w, huw, htl⟩
    rw [stepBij_stepIFamily_graph, mem_stepISignedGraph_iff] at huw
    rcases ih w v htl with hF_tl | ⟨j, k, hwz, hvz⟩ | ⟨j, k, hwr, hvr⟩
    · rcases huw with hold | ⟨t, _, ⟨huz, hwz⟩ | ⟨hur, hwr⟩⟩ | ⟨t, _, ⟨huz, hwz⟩ | ⟨hur, hwr⟩⟩
      · exact Or.inl ⟨w, hold, hF_tl⟩
      · cases tl with
        | nil =>
          simp only [hasPath_nil] at hF_tl
          exact Or.inr (Or.inl ⟨t.castSucc, t.succ, huz, hF_tl ▸ hwz⟩)
        | cons q rest =>
          have hwC : w ∈ C := mem_insert_of_mem x₀
            (mem_familyCoords_of_hasPath_nonempty (List.cons_ne_nil q rest) hF_tl).1
          exact False.elim (hz_notC t.succ (hwz ▸ hwC))
      · cases tl with
        | nil =>
          simp only [hasPath_nil] at hF_tl
          exact Or.inr (Or.inr ⟨t.castSucc, t.succ, hur, hF_tl ▸ hwr⟩)
        | cons q rest =>
          have hwC : w ∈ C := mem_insert_of_mem x₀
            (mem_familyCoords_of_hasPath_nonempty (List.cons_ne_nil q rest) hF_tl).1
          exact False.elim (hr_notC t.succ (hwr ▸ hwC))
      · cases tl with
        | nil =>
          simp only [hasPath_nil] at hF_tl
          exact Or.inr (Or.inl ⟨t.succ, t.castSucc, huz, hF_tl ▸ hwz⟩)
        | cons q rest =>
          have hwC : w ∈ C := mem_insert_of_mem x₀
            (mem_familyCoords_of_hasPath_nonempty (List.cons_ne_nil q rest) hF_tl).1
          exact False.elim (hz_notC t.castSucc (hwz ▸ hwC))
      · cases tl with
        | nil =>
          simp only [hasPath_nil] at hF_tl
          exact Or.inr (Or.inr ⟨t.succ, t.castSucc, hur, hF_tl ▸ hwr⟩)
        | cons q rest =>
          have hwC : w ∈ C := mem_insert_of_mem x₀
            (mem_familyCoords_of_hasPath_nonempty (List.cons_ne_nil q rest) hF_tl).1
          exact False.elim (hr_notC t.castSucc (hwr ▸ hwC))
    · rcases huw with hold | ⟨t, _, ⟨huz, _⟩ | ⟨_, hwr⟩⟩ | ⟨t, _, ⟨huz, _⟩ | ⟨_, hwr⟩⟩
      · exact False.elim (hz_notC j (hwz ▸
          mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold).2))
      · exact Or.inr (Or.inl ⟨t.castSucc, k, huz, hvz⟩)
      · exact False.elim (hzr_ne j t.succ (hwz.symm.trans hwr))
      · exact Or.inr (Or.inl ⟨t.succ, k, huz, hvz⟩)
      · exact False.elim (hzr_ne j t.castSucc (hwz.symm.trans hwr))
    · rcases huw with hold | ⟨t, _, ⟨_, hwz⟩ | ⟨hur, _⟩⟩ | ⟨t, _, ⟨_, hwz⟩ | ⟨hur, _⟩⟩
      · exact False.elim (hr_notC j (hwr ▸
          mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold).2))
      · exact False.elim (hzr_ne t.succ j (hwz.symm.trans hwr))
      · exact Or.inr (Or.inr ⟨t.castSucc, k, hur, hvr⟩)
      · exact False.elim (hzr_ne t.castSucc j (hwz.symm.trans hwr))
      · exact Or.inr (Or.inr ⟨t.succ, k, hur, hvr⟩)

theorem hasPath_zPt_iff_rPt {ι : Type*} (F : ι → PartialBij)
    (S₀ : List (ι × Bool)) (hs : 0 < S₀.length) (hred₀ : FreeGroup.IsReduced S₀) (x₀ : ℝ)
    {b : Fin (2 * S₀.length) → ℝ} (hli : LinearIndependent ℚ b)
    (hdisj : Disjoint (span ℚ (insert x₀ (familyCoords F))) (span ℚ (range b))) :
    ∀ (S : List (ι × Bool)) (j k : Fin (S₀.length + 1)),
      HasPath (stepIFamily F S₀ hs hred₀ x₀ hli hdisj) S
        (zPt S₀.length hs b j) (zPt S₀.length hs b k) ↔
      HasPath (stepIFamily F S₀ hs hred₀ x₀ hli hdisj) S
        (rPt S₀.length hs x₀ b j) (rPt S₀.length hs x₀ b k) := by
  let F' := stepIFamily F S₀ hs hred₀ x₀ hli hdisj
  let C := insert x₀ (familyCoords F)
  have hx₀C : x₀ ∈ C := mem_insert x₀ _
  have hz_notC := fun m => zPt_notMem (C := C) hs hli hdisj m
  have hr_notC := fun m => rPt_notMem (C := C) hx₀C hs hli hdisj m
  have hz_inj := zPt_injective (C := C) hs hli hdisj
  have hr_inj := rPt_injective (C := C) hx₀C hs hli hdisj
  have hzr_ne := zPt_ne_rPt (C := C) hx₀C hs hli hdisj
  have hstep_zr : ∀ (p : ι × Bool) (j m : Fin (S₀.length + 1)),
      (zPt S₀.length hs b j, zPt S₀.length hs b m) ∈ (stepBij F' p).graph ↔
      (rPt S₀.length hs x₀ b j, rPt S₀.length hs x₀ b m) ∈ (stepBij F' p).graph := by
    intro p j m
    rw [stepBij_stepIFamily_graph, mem_stepISignedGraph_iff, mem_stepISignedGraph_iff]
    constructor
    · rintro (hold | ⟨t, htp, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ | ⟨t, htp, ⟨h1, h2⟩ | ⟨h1, _⟩⟩)
      · exact False.elim (hz_notC j (mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold).1))
      · exact Or.inr (Or.inl ⟨t, htp, Or.inr ⟨hz_inj h1 ▸ rfl, hz_inj h2 ▸ rfl⟩⟩)
      · exact False.elim (hzr_ne j t.castSucc h1)
      · exact Or.inr (Or.inr ⟨t, htp, Or.inr ⟨hz_inj h1 ▸ rfl, hz_inj h2 ▸ rfl⟩⟩)
      · exact False.elim (hzr_ne j t.succ h1)
    · rintro (hold | ⟨t, htp, ⟨h1, _⟩ | ⟨h1, h2⟩⟩ | ⟨t, htp, ⟨h1, _⟩ | ⟨h1, h2⟩⟩)
      · exact False.elim (hr_notC j (mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold).1))
      · exact False.elim (hzr_ne t.castSucc j h1.symm)
      · exact Or.inr (Or.inl ⟨t, htp, Or.inl ⟨hr_inj h1 ▸ rfl, hr_inj h2 ▸ rfl⟩⟩)
      · exact False.elim (hzr_ne t.succ j h1.symm)
      · exact Or.inr (Or.inr ⟨t, htp, Or.inl ⟨hr_inj h1 ▸ rfl, hr_inj h2 ▸ rfl⟩⟩)
  intro S
  induction S with
  | nil =>
    intro j k
    simp only [hasPath_nil]
    exact ⟨fun h => hr_inj.eq_iff.mpr (hz_inj h), fun h => hz_inj.eq_iff.mpr (hr_inj h)⟩
  | cons p tl ih =>
    intro j k
    constructor
    · rintro ⟨w, hzw, htl⟩
      rcases hasPath_stepIFamily_partition F S₀ hs hred₀ x₀ hli hdisj [p]
          (zPt S₀.length hs b j) w ⟨w, hzw, rfl⟩ with
        hF1 | ⟨_, m, _, rfl⟩ | ⟨_, _, hjr, _⟩
      · exact False.elim (hz_notC j
          (mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty (by simp) hF1).1))
      · exact ⟨rPt S₀.length hs x₀ b m, (hstep_zr p j m).mp hzw, (ih m k).mp htl⟩
      · exact False.elim (hzr_ne j _ hjr)
    · rintro ⟨w, hrw, htl⟩
      rcases hasPath_stepIFamily_partition F S₀ hs hred₀ x₀ hli hdisj [p]
          (rPt S₀.length hs x₀ b j) w ⟨w, hrw, rfl⟩ with
        hF1 | ⟨_, _, hjz, _⟩ | ⟨_, m, _, rfl⟩
      · exact False.elim (hr_notC j
          (mem_insert_of_mem x₀ (mem_familyCoords_of_hasPath_nonempty (by simp) hF1).1))
      · exact False.elim (hzr_ne _ j hjz.symm)
      · exact ⟨zPt S₀.length hs b m, (hstep_zr p j m).mpr hrw, (ih m k).mpr htl⟩

theorem hasPath_S₀_full {ι : Type*} (F : ι → PartialBij)
    (S₀ : List (ι × Bool)) (hs : 0 < S₀.length) (hred₀ : FreeGroup.IsReduced S₀) (x₀ : ℝ)
    {b : Fin (2 * S₀.length) → ℝ} (hli : LinearIndependent ℚ b)
    (hdisj : Disjoint (span ℚ (insert x₀ (familyCoords F))) (span ℚ (range b))) :
    HasPath (stepIFamily F S₀ hs hred₀ x₀ hli hdisj) S₀
      (zPt S₀.length hs b 0) (zPt S₀.length hs b (Fin.last S₀.length)) := by
  let F' := stepIFamily F S₀ hs hred₀ x₀ hli hdisj
  have hsuff : ∀ (n : ℕ) (k : ℕ) (hk : k ≤ S₀.length), S₀.length - k = n →
      HasPath F' (S₀.drop k) (zPt S₀.length hs b ⟨k, Nat.lt_succ_of_le hk⟩)
        (zPt S₀.length hs b (Fin.last S₀.length)) := by
    intro n
    induction n with
    | zero =>
      intro k hk hdiff
      have heq : k = S₀.length := by omega
      subst heq
      simp [Fin.last]
    | succ n' ih =>
      intro k hk hdiff
      have hlt : k < S₀.length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      refine ⟨zPt S₀.length hs b ⟨k + 1, Nat.succ_lt_succ hlt⟩, ?_,
        ih (k + 1) hlt (by omega)⟩
      rw [stepBij_stepIFamily_graph, mem_stepISignedGraph_iff]
      exact Or.inr (Or.inl ⟨⟨k, hlt⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩)
  simpa using hsuff S₀.length 0 (Nat.zero_le _) (Nat.sub_zero _)

theorem hasPath_zPt_forward {ι : Type*} (F : ι → PartialBij)
    (S₀ : List (ι × Bool)) (hs : 0 < S₀.length) (hred₀ : FreeGroup.IsReduced S₀) (x₀ : ℝ)
    {b : Fin (2 * S₀.length) → ℝ} (hli : LinearIndependent ℚ b)
    (hdisj : Disjoint (span ℚ (insert x₀ (familyCoords F))) (span ℚ (range b))) :
    ∀ (S : List (ι × Bool)) (k : ℕ) (hk : k ≤ S₀.length) (v : ℝ),
      FreeGroup.IsReduced S →
      HasPath (stepIFamily F S₀ hs hred₀ x₀ hli hdisj) S
        (zPt S₀.length hs b ⟨k, Nat.lt_succ_of_le hk⟩) v →
      (∀ (hk0 : 0 < k) (q : ι × Bool) (tl : List (ι × Bool)),
        S = q :: tl → q ≠ invLetter (S₀[k - 1]'(by omega))) →
      ∃ hk_end : k + S.length ≤ S₀.length,
        (∀ (j : ℕ) (hj : j < S.length),
          S[j]'hj = S₀[k + j]'(by omega)) ∧
        v = zPt S₀.length hs b ⟨k + S.length, Nat.lt_succ_of_le hk_end⟩ := by
  let C := insert x₀ (familyCoords F)
  have hx₀C : x₀ ∈ C := mem_insert x₀ _
  have hz_notC := fun m => zPt_notMem (C := C) hs hli hdisj m
  have hz_inj := zPt_injective (C := C) hs hli hdisj
  have hzr_ne := zPt_ne_rPt (C := C) hx₀C hs hli hdisj
  intro S
  induction S with
  | nil =>
    intro k hk v _ hpath _
    refine ⟨by simpa using hk, fun j hj => by simp at hj, ?_⟩
    simpa using hpath.symm
  | cons q tl ih =>
    intro k hk v hred ⟨w, hzw, htl⟩ hno_back
    have hred_tl : FreeGroup.IsReduced tl := by
      cases tl with
      | nil => exact FreeGroup.IsReduced.nil
      | cons q' rest => exact (FreeGroup.isReduced_cons_cons.mp hred).2
    rw [stepBij_stepIFamily_graph, mem_stepISignedGraph_iff] at hzw
    rcases hzw with hold | ⟨t, htp, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ | ⟨t, htp, ⟨h1, _⟩ | ⟨h1, _⟩⟩
    · exact False.elim (hz_notC ⟨k, Nat.lt_succ_of_le hk⟩
        (mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold).1))
    · have hk_eq : k = t.1 := congrArg Fin.val (hz_inj h1)
      have hk_lt : k < S₀.length := hk_eq ▸ t.2
      have hq_eq : q = S₀[k]'hk_lt := by
        rw [← htp]
        congr 1
        exact hk_eq.symm
      have hw_eq : w = zPt S₀.length hs b ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ := by
        rw [h2]
        congr 1
        exact Fin.ext (by simp [hk_eq])
      rw [hw_eq] at htl
      have hno_back_tl : ∀ (hk1 : 0 < k + 1) (q' : ι × Bool) (rest : List (ι × Bool)),
          tl = q' :: rest → q' ≠ invLetter (S₀[k + 1 - 1]'(by omega)) := by
        intro _ q' rest htl_eq hcontra
        rw [htl_eq, FreeGroup.isReduced_cons_cons] at hred
        have hS0 : S₀[k + 1 - 1]'(by omega) = S₀[k]'hk_lt := by congr 1
        rw [hS0, ← hq_eq] at hcontra
        have h1' : q.1 = q'.1 := by simpa using (congrArg Prod.fst hcontra).symm
        have h2' : q'.2 = !q.2 := by simpa using congrArg Prod.snd hcontra
        have hsame := hred.1 h1'
        rw [hsame] at h2'
        cases q.2 <;> simp at h2'
      rcases ih (k + 1) hk_lt v hred_tl htl hno_back_tl with ⟨hend, hget, hv⟩
      have hend' : k + (q :: tl).length ≤ S₀.length := by
        simp only [List.length_cons]
        omega
      refine ⟨hend', ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simpa using hq_eq
        | succ j' =>
          have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
          have hidx : k + 1 + j' = k + (j' + 1) := by omega
          simpa [hidx] using hget j' hj'
      · rw [hv]
        congr 1
        exact Fin.ext (by simp only [List.length_cons]; omega)
    · exact False.elim (hzr_ne ⟨k, Nat.lt_succ_of_le hk⟩ t.castSucc h1)
    · have hk_eq : k = t.1 + 1 := congrArg Fin.val (hz_inj h1)
      have hk_pos : 0 < k := by omega
      have ht_eq : S₀[k - 1]'(by omega) = S₀[t.1] := by congr 1; omega
      exact False.elim (hno_back hk_pos q tl rfl (by rw [ht_eq, htp]))
    · exact False.elim (hzr_ne ⟨k, Nat.lt_succ_of_le hk⟩ t.succ h1)

theorem hasPath_zPt_backward {ι : Type*} (F : ι → PartialBij)
    (S₀ : List (ι × Bool)) (hs : 0 < S₀.length) (hred₀ : FreeGroup.IsReduced S₀) (x₀ : ℝ)
    {b : Fin (2 * S₀.length) → ℝ} (hli : LinearIndependent ℚ b)
    (hdisj : Disjoint (span ℚ (insert x₀ (familyCoords F))) (span ℚ (range b))) :
    ∀ (S : List (ι × Bool)) (k : ℕ) (hk : k ≤ S₀.length) (v : ℝ),
      FreeGroup.IsReduced S →
      HasPath (stepIFamily F S₀ hs hred₀ x₀ hli hdisj) S
        (zPt S₀.length hs b ⟨k, Nat.lt_succ_of_le hk⟩) v →
      (∀ (hks : k < S₀.length) (q : ι × Bool) (tl : List (ι × Bool)),
        S = q :: tl → q ≠ S₀[k]'hks) →
      ∃ _hk_end : S.length ≤ k,
        (∀ (j : ℕ) (hj : j < S.length),
          S[j]'hj = invLetter (S₀[k - 1 - j]'(by omega))) ∧
        v = zPt S₀.length hs b ⟨k - S.length, by omega⟩ := by
  let C := insert x₀ (familyCoords F)
  have hx₀C : x₀ ∈ C := mem_insert x₀ _
  have hz_notC := fun m => zPt_notMem (C := C) hs hli hdisj m
  have hz_inj := zPt_injective (C := C) hs hli hdisj
  have hzr_ne := zPt_ne_rPt (C := C) hx₀C hs hli hdisj
  intro S
  induction S with
  | nil =>
    intro k hk v _ hpath _
    refine ⟨Nat.zero_le k, fun j hj => by simp at hj, ?_⟩
    simpa using hpath.symm
  | cons q tl ih =>
    intro k hk v hred ⟨w, hzw, htl⟩ hno_fwd
    have hred_tl : FreeGroup.IsReduced tl := by
      cases tl with
      | nil => exact FreeGroup.IsReduced.nil
      | cons q' rest => exact (FreeGroup.isReduced_cons_cons.mp hred).2
    rw [stepBij_stepIFamily_graph, mem_stepISignedGraph_iff] at hzw
    rcases hzw with hold | ⟨t, htp, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨t, htp, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
    · exact False.elim (hz_notC ⟨k, Nat.lt_succ_of_le hk⟩
        (mem_insert_of_mem x₀ (mem_familyCoords_of_stepBij hold).1))
    · have hk_eq : k = t.1 := congrArg Fin.val (hz_inj h1)
      have hk_lt : k < S₀.length := hk_eq ▸ t.2
      have ht_eq : S₀[k]'hk_lt = S₀[t.1] := by congr 1
      exact False.elim (hno_fwd hk_lt q tl rfl (by rw [ht_eq, htp]))
    · exact False.elim (hzr_ne ⟨k, Nat.lt_succ_of_le hk⟩ t.castSucc h1)
    · have hk_eq : k = t.1 + 1 := congrArg Fin.val (hz_inj h1)
      have ht_lt : t.1 < S₀.length := t.2
      have hq_eq : q = invLetter (S₀[t.1]'ht_lt) := htp.symm
      have hw_eq : w = zPt S₀.length hs b ⟨t.1, Nat.lt_succ_of_le (Nat.le_of_lt ht_lt)⟩ := h2
      rw [hw_eq] at htl
      have hno_fwd_tl : ∀ (hts : t.1 < S₀.length) (q' : ι × Bool) (rest : List (ι × Bool)),
          tl = q' :: rest → q' ≠ S₀[t.1]'hts := by
        intro _ q' rest htl_eq hcontra
        rw [htl_eq, FreeGroup.isReduced_cons_cons] at hred
        rw [hq_eq, hcontra] at hred
        have hsame := hred.1 rfl
        rw [invLetter_snd] at hsame
        cases (S₀[t.1]'ht_lt).2 <;> simp at hsame
      rcases ih t.1 (Nat.le_of_lt ht_lt) v hred_tl htl hno_fwd_tl with ⟨hend, hget, hv⟩
      have hend' : (q :: tl).length ≤ k := by
        simp only [List.length_cons]
        omega
      refine ⟨hend', ?_, ?_⟩
      · intro j hj
        cases j with
        | zero =>
          have hsub : k - 1 - 0 = t.1 := by omega
          simpa [hsub] using hq_eq
        | succ j' =>
          have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
          have hsub : k - 1 - (j' + 1) = t.1 - 1 - j' := by omega
          simpa [hsub] using hget j' hj'
      · rw [hv]
        congr 1
        exact Fin.ext (by simp only [List.length_cons]; omega)
    · exact False.elim (hzr_ne ⟨k, Nat.lt_succ_of_le hk⟩ t.succ h1)

end Papers.arxiv_2306_12445
