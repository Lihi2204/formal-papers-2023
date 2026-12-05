module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal and Nesar Hossain, "Rough
   Statistical Convergence of Double Sequences in Probabilistic Normed Spaces", arXiv:2302.11142
   (2023-02-21), https://arxiv.org/abs/2302.11142. Original paper copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors or licensors
   is implied. See README.md.
-/

public import Papers.arxiv_2302_11142.Defs

/-!
# Properties of Rough Statistical Convergence of Double Sequences

Core structural, boundedness, algebraic, topological, geometric, and diameter properties of rough
statistical convergence of double sequences in Šerstnev probabilistic normed spaces, corresponding
to Section 3 (`main.tex` lines 190–266) of Mondal–Hossain, *Rough statistical convergence of double
sequences in probabilistic normed spaces* (`arXiv:2302.11142`):

1. **Dense subsequences**: preservation of `PnsRoughStatDoubleTendsto` and inclusion of
   `pnsRoughStatDoubleLimSet` under dense double subsequences.
2. **Statistical boundedness**: nonempty rough statistical double limit sets imply statistical
   boundedness in every probabilistic normed space, uniform statistical boundedness yields `0` as a
   rough statistical limit for some `r > 0`, and statistical boundedness is equivalent to nonempty
   rough statistical double limit sets for `heavisideProbNorm`.
3. **Algebraic properties**: faithful additive and nonzero scalar multiplication laws for
   `PnsRoughStatDoubleTendsto` with scaled roughness parameters (`r₁ + r₂` and `|α| * r`), plus
   fixed-roughness specializations for statistical perturbations (`r₂ = 0`) and contractions
   (`|α| ≤ 1`).
4. **Closedness**: closedness of `pnsRoughStatDoubleLimSet` in `pnsTopology ϑ` and closure under
   `PnsDoubleTendsto`.
5. **Convexity**: convexity of `pnsRoughStatDoubleLimSet ϑ x r` for every `r ≥ 0`.
6. **Approximation sufficiency**: statistical convergence of a sequence `y` staying within
   probabilistic ball radius `r` of `x` implies `r`-rough statistical convergence of `x`.
7. **Diameter bound**: no two points in `pnsRoughStatDoubleLimSet ϑ x r` (`r > 0`) can have
   `ϑ (x₁ - x₂) (m * r) ≤ 1 - λ` for `m > 2` and `λ ∈ (0, 1)`.

## Main declarations (`namespace Papers.arxiv_2302_11142`)

- `PnsRoughStatDoubleTendsto.subseq`, `pnsRoughStatDoubleLimSet_subset_subseq`
- `isPnsStatBounded_of_nonempty_pnsRoughStatDoubleLimSet`,
  `isPnsStatBounded_of_exists_pos_nonempty_pnsRoughStatDoubleLimSet`,
  `zero_mem_pnsRoughStatDoubleLimSet_of_isPnsUniformStatBounded`,
  `isPnsStatBounded_iff_exists_pos_nonempty_pnsRoughStatDoubleLimSet_heaviside`
- `PnsRoughStatDoubleTendsto.add`, `PnsRoughStatDoubleTendsto.add_stat`,
  `PnsRoughStatDoubleTendsto.smul`, `PnsRoughStatDoubleTendsto.smul_of_abs_le_one`
- `pnsDoubleTendsto_mem_pnsRoughStatDoubleLimSet`, `isClosed_pnsRoughStatDoubleLimSet`
- `convex_pnsRoughStatDoubleLimSet`
- `pnsRoughStatDoubleTendsto_of_exists_pnsStatDoubleTendsto`
- `one_sub_lt_of_mem_pnsRoughStatDoubleLimSet`, `not_exists_mem_pnsRoughStatDoubleLimSet_le`

## Source correspondence

From `main.tex` (`arXiv:2302.11142`, Section 3):

- Unlabelled dense-subsequence theorem (`main.tex` lines 190–196):
  `PnsRoughStatDoubleTendsto.subseq`, `pnsRoughStatDoubleLimSet_subset_subseq`.
- Unlabelled statistical-boundedness theorem (`main.tex` lines 202–210):
  `isPnsStatBounded_of_nonempty_pnsRoughStatDoubleLimSet`,
  `isPnsStatBounded_of_exists_pos_nonempty_pnsRoughStatDoubleLimSet`,
  `zero_mem_pnsRoughStatDoubleLimSet_of_isPnsUniformStatBounded`,
  `isPnsStatBounded_iff_exists_pos_nonempty_pnsRoughStatDoubleLimSet_heaviside`.
- Unlabelled algebraic-properties theorem (`main.tex` lines 214–228):
  `PnsRoughStatDoubleTendsto.add`, `PnsRoughStatDoubleTendsto.add_stat`,
  `PnsRoughStatDoubleTendsto.smul`, `PnsRoughStatDoubleTendsto.smul_of_abs_le_one`.
- Unlabelled closedness theorem (`main.tex` lines 232–238):
  `pnsDoubleTendsto_mem_pnsRoughStatDoubleLimSet`, `isClosed_pnsRoughStatDoubleLimSet`.
- Unlabelled convexity theorem (`main.tex` lines 240–246):
  `convex_pnsRoughStatDoubleLimSet`.
- Unlabelled approximation theorem (`main.tex` lines 248–254):
  `pnsRoughStatDoubleTendsto_of_exists_pnsStatDoubleTendsto`.
- Unlabelled diameter-bound theorem (`main.tex` lines 257–266, with ):
  `one_sub_lt_of_mem_pnsRoughStatDoubleLimSet`, `not_exists_mem_pnsRoughStatDoubleLimSet_le`.

## Formalization notes

- **Statistical boundedness characterization (`main.tex` lines 202–210)**: the converse direction
  (`isPnsStatBounded_of_nonempty_pnsRoughStatDoubleLimSet`) holds in every probabilistic normed
  space for any `r`, whereas the forward implication fails as stated for `IsPnsStatBounded` in
  general (for instance on `normProbNorm ℝ`, because the bound `G` in `IsPnsStatBounded` depends
  on `λ` while `r` is fixed and the definition uses radius `r + ε` rather than `r + G`). The
  repaired forward implication holds under uniform statistical boundedness
  (`zero_mem_pnsRoughStatDoubleLimSet_of_isPnsUniformStatBounded`), and the full equivalence holds
  on any normed space equipped with `heavisideProbNorm`.
- **Algebraic characterization (`main.tex` lines 214–228)**: the fixed-radius `r` claims for
  both addition and nonzero scalar multiplication fail in general (for instance on
  `heavisideProbNorm ℝ`, because the source proof assumes control at `(r + ε) / 2` and
  `(r + ε) / |α|` rather than `r + ε`). The repaired laws hold with roughness `r₁ + r₂` for
  addition, unchanged `r` when adding a statistically convergent sequence, `|α| * r` for nonzero
  scalar multiplication, and unchanged `r` when `0 < |α| ≤ 1`.
- **Convexity (`main.tex` lines 240–246)**: the statement qualifies convexity by "for some $r > 0$"
  whereas it holds for every `r ≥ 0`; additionally, the proof splits `r + ε` evenly as
  `(r + ε) / 2 + (r + ε) / 2` (invoking unproved control at `(r + ε) / (2 * (1 - t))` and
  `(r + ε) / (2 * t)`), whereas splitting `r + ε = a * (r + ε) + b * (r + ε)` for `a + b = 1`
  with `a, b > 0` uses only radius `r + ε`.
- **Approximation sufficiency (`main.tex` line 253)**: the proof writes `\vartheta(y_{ij}-\xi;r)`
  instead of `\vartheta(y_{ij}-\xi;\varepsilon)` and `1-\lambda` instead of `1-s`; the theorem
  statement itself holds as written for `r > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2302_11142

open PaperLib
open Filter Set ProbabilisticNorm
open scoped Topology

/-! ### Dense Subsequences -/

section DenseSubsequence

variable {X : Type*} [Sub X]

/-- Rough double statistical convergence of a double sequence is inherited by any dense double
subsequence. -/
theorem PnsRoughStatDoubleTendsto.subseq {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {r : ℝ} {β : X}
    (h : PnsRoughStatDoubleTendsto ϑ x r β) {j k : ℕ → ℕ}
    (hjk : DoubleSequence.IsDenseDoubleSubseq j k) :
    PnsRoughStatDoubleTendsto ϑ (fun p q ↦ x (j p) (k q)) r β := by
  rw [pnsRoughStatDoubleTendsto_iff] at h ⊢
  intro ε hε lam hlam
  have hset : {p : ℕ × ℕ | ϑ (x (j p.1) (k p.2) - β) (r + ε) ≤ 1 - lam} =
      {p : ℕ × ℕ | (j p.1, k p.2) ∈ {q : ℕ × ℕ | ϑ (x q.1 q.2 - β) (r + ε) ≤ 1 - lam}} := by
    ext p
    simp only [Set.mem_ofPred_eq]
  rw [hset]
  exact hjk.hasDoubleDensity_zero_preimage (h ε hε lam hlam)

/-- The `r`-rough statistical double limit set of a double sequence is contained in that of any
dense double subsequence. -/
theorem pnsRoughStatDoubleLimSet_subset_subseq (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ)
    {j k : ℕ → ℕ} (hjk : DoubleSequence.IsDenseDoubleSubseq j k) :
    pnsRoughStatDoubleLimSet ϑ x r ⊆ pnsRoughStatDoubleLimSet ϑ (fun p q ↦ x (j p) (k q)) r :=
  fun _ hβ ↦ (mem_pnsRoughStatDoubleLimSet_iff.mp hβ).subseq hjk

end DenseSubsequence

/-! ### Statistical Boundedness, Algebraic, Topological, and Geometric Properties -/

section ProbabilisticNormSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ϑ : X → ℝ → ℝ} {T : TNorm}

private lemma nonneg_r_of_pnsRoughStatDoubleTendsto (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r : ℝ} {β : X} (h : PnsRoughStatDoubleTendsto ϑ x r β) : 0 ≤ r := by
  by_contra! hr
  have hden := (pnsRoughStatDoubleTendsto_iff.mp h) (-r / 2) (by linarith) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have huniv : {p : ℕ × ℕ | ϑ (x p.1 p.2 - β) (r + -r / 2) ≤ 1 - (1 / 2 : ℝ)} = Set.univ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [hϑ.eq_zero_of_nonpos _ (by linarith)]
    norm_num
  rw [huniv] at hden
  have h01 := hden.unique DoubleSequence.hasDoubleDensity_univ
  norm_num at h01

/-- If `pnsRoughStatDoubleLimSet ϑ x r` is nonempty in a probabilistic normed space (for any
roughness parameter `r`), then `x` is statistically bounded with respect to `ϑ`. -/
theorem isPnsStatBounded_of_nonempty_pnsRoughStatDoubleLimSet (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r : ℝ} (h : (pnsRoughStatDoubleLimSet ϑ x r).Nonempty) :
    IsPnsStatBounded ϑ x := by
  rcases h with ⟨ξ, hξ⟩
  rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff] at hξ
  rw [isPnsStatBounded_iff]
  intro lam hlam
  rcases hϑ.triangle_lt hlam with ⟨s, hs, htri⟩
  have h1s : 1 - s < (1 : ℝ) := by linarith [hs.1]
  have hev : ∀ᶠ t in Filter.atTop, 1 - s < ϑ ξ t :=
    (hϑ.tendsto_atTop ξ) (IsOpen.mem_nhds isOpen_Ioi h1s)
  rcases (hev.and (Filter.eventually_gt_atTop (0 : ℝ))).exists with ⟨t₀, ht₀_val, ht₀_pos⟩
  set ε : ℝ := max 1 (1 - r)
  have hε_pos : 0 < ε := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hrε_pos : 0 < r + ε := by
    have hle : 1 - r ≤ ε := le_max_right _ _
    linarith
  refine ⟨(r + ε) + t₀, add_pos hrε_pos ht₀_pos, ?_⟩
  refine (hξ ε hε_pos s hs).zero_of_subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp ⊢
  by_contra! hlt
  have htri_lt := htri (x p.1 p.2 - ξ) ξ hrε_pos.le ht₀_pos.le hlt ht₀_val
  rw [sub_add_cancel] at htri_lt
  exact absurd htri_lt (not_lt.mpr hp)

/-- If `pnsRoughStatDoubleLimSet ϑ x r` is nonempty for some `r > 0` in a probabilistic normed
space, then `x` is statistically bounded with respect to `ϑ`. -/
theorem isPnsStatBounded_of_exists_pos_nonempty_pnsRoughStatDoubleLimSet
    (hϑ : IsProbabilisticNorm ϑ T) {x : ℕ → ℕ → X}
    (h : ∃ r > 0, (pnsRoughStatDoubleLimSet ϑ x r).Nonempty) : IsPnsStatBounded ϑ x :=
  let ⟨_, _, hne⟩ := h
  isPnsStatBounded_of_nonempty_pnsRoughStatDoubleLimSet hϑ hne

/-- If `x` is uniformly statistically bounded with respect to `ϑ`, then `0` belongs to
`pnsRoughStatDoubleLimSet ϑ x r` for some `r > 0`. -/
theorem zero_mem_pnsRoughStatDoubleLimSet_of_isPnsUniformStatBounded
    (hϑ : IsProbabilisticNorm ϑ T) {x : ℕ → ℕ → X} (h : IsPnsUniformStatBounded ϑ x) :
    ∃ r > 0, (0 : X) ∈ pnsRoughStatDoubleLimSet ϑ x r := by
  rcases (isPnsUniformStatBounded_iff).mp h with ⟨G, hG, hden⟩
  refine ⟨G, hG, ?_⟩
  rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff]
  intro ε hε lam hlam
  refine (hden lam hlam).zero_of_subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq, sub_zero] at hp
  rw [Set.mem_ofPred_eq]
  exact (hϑ.monotone (x p.1 p.2) (by linarith)).trans hp

/-- Additive law for rough double statistical convergence: if `x` converges `r₁`-roughly
statistically to `β` (`0 ≤ r₁`) and `y` converges `r₂`-roughly statistically to `η` (`0 ≤ r₂`),
then `fun m n ↦ x m n + y m n` converges `(r₁ + r₂)`-roughly statistically to `β + η`. -/
theorem PnsRoughStatDoubleTendsto.add (hϑ : IsProbabilisticNorm ϑ T)
    {x y : ℕ → ℕ → X} {r₁ r₂ : ℝ} {β η : X} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hx : PnsRoughStatDoubleTendsto ϑ x r₁ β) (hy : PnsRoughStatDoubleTendsto ϑ y r₂ η) :
    PnsRoughStatDoubleTendsto ϑ (fun m n ↦ x m n + y m n) (r₁ + r₂) (β + η) := by
  rw [pnsRoughStatDoubleTendsto_iff] at hx hy ⊢
  intro ε hε lam hlam
  rcases hϑ.triangle_lt hlam with ⟨s, hs, htri⟩
  have hA := hx (ε / 2) (half_pos hε) s hs
  have hB := hy (ε / 2) (half_pos hε) s hs
  refine (hA.union_zero hB).zero_of_subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_contra! hnot
  have htri_lt := htri (x p.1 p.2 - β) (y p.1 p.2 - η) (by linarith) (by linarith) hnot.1 hnot.2
  have hvec : (x p.1 p.2 - β) + (y p.1 p.2 - η) = x p.1 p.2 + y p.1 p.2 - (β + η) := by abel
  have hrad : (r₁ + ε / 2) + (r₂ + ε / 2) = (r₁ + r₂) + ε := by ring
  rw [hvec, hrad] at htri_lt
  exact absurd htri_lt (not_lt.mpr hp)

/-- Adding a double statistically convergent sequence preserves the roughness degree `r` of rough
double statistical convergence. -/
theorem PnsRoughStatDoubleTendsto.add_stat (hϑ : IsProbabilisticNorm ϑ T)
    {x y : ℕ → ℕ → X} {r : ℝ} {β η : X}
    (hx : PnsRoughStatDoubleTendsto ϑ x r β) (hy : PnsStatDoubleTendsto ϑ y η) :
    PnsRoughStatDoubleTendsto ϑ (fun m n ↦ x m n + y m n) r (β + η) := by
  have hr : 0 ≤ r := nonneg_r_of_pnsRoughStatDoubleTendsto hϑ hx
  simpa only [add_zero] using hx.add hϑ hr le_rfl (pnsRoughStatDoubleTendsto_zero_iff.mpr hy)

/-- Nonzero scalar multiplication scales the roughness degree by `|α|`: for `0 ≤ r` and `α ≠ 0`,
`PnsRoughStatDoubleTendsto ϑ x r β` implies
`PnsRoughStatDoubleTendsto ϑ (fun m n ↦ α • x m n) (|α| * r) (α • β)`. -/
theorem PnsRoughStatDoubleTendsto.smul (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r : ℝ} {β : X} (hr : 0 ≤ r) {α : ℝ} (hα : α ≠ 0)
    (hx : PnsRoughStatDoubleTendsto ϑ x r β) :
    PnsRoughStatDoubleTendsto ϑ (fun m n ↦ α • x m n) (|α| * r) (α • β) := by
  rw [pnsRoughStatDoubleTendsto_iff] at hx ⊢
  intro ε hε lam hlam
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hset : {p : ℕ × ℕ | ϑ (α • x p.1 p.2 - α • β) (|α| * r + ε) ≤ 1 - lam} =
      {p : ℕ × ℕ | ϑ (x p.1 p.2 - β) (r + ε / |α|) ≤ 1 - lam} := by
    ext p
    have hrad_pos : 0 < |α| * r + ε := add_pos_of_nonneg_of_pos (mul_nonneg hα_pos.le hr) hε
    have hrad_eq : (|α| * r + ε) / |α| = r + ε / |α| := by
      field_simp [hα_pos.ne']
    simp only [Set.mem_ofPred_eq, ← smul_sub, hϑ.smul_apply α hα (x p.1 p.2 - β) hrad_pos,
      hrad_eq]
  rw [hset]
  exact hx (ε / |α|) (div_pos hε hα_pos) lam hlam

/-- Contractive nonzero scalar multiplication (`α ≠ 0` and `|α| ≤ 1`) preserves the roughness
degree `r ≥ 0` of rough double statistical convergence. -/
theorem PnsRoughStatDoubleTendsto.smul_of_abs_le_one (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r : ℝ} {β : X} (hr : 0 ≤ r) {α : ℝ} (hα : α ≠ 0) (hα_le : |α| ≤ 1)
    (hx : PnsRoughStatDoubleTendsto ϑ x r β) :
    PnsRoughStatDoubleTendsto ϑ (fun m n ↦ α • x m n) r (α • β) :=
  (hx.smul hϑ hr hα).mono_r hϑ (mul_le_of_le_one_left hr hα_le)

/-- If a double sequence `y` taking values in `pnsRoughStatDoubleLimSet ϑ x r` converges in the
sense of `PnsDoubleTendsto` to `β`, then `β ∈ pnsRoughStatDoubleLimSet ϑ x r`. -/
theorem pnsDoubleTendsto_mem_pnsRoughStatDoubleLimSet (hϑ : IsProbabilisticNorm ϑ T)
    {x y : ℕ → ℕ → X} {r : ℝ} {β : X}
    (hy_mem : ∀ m n : ℕ, y m n ∈ pnsRoughStatDoubleLimSet ϑ x r)
    (hy_lim : PnsDoubleTendsto ϑ y β) :
    β ∈ pnsRoughStatDoubleLimSet ϑ x r := by
  have hr : 0 ≤ r :=
    nonneg_r_of_pnsRoughStatDoubleTendsto hϑ ((mem_pnsRoughStatDoubleLimSet_iff).mp (hy_mem 0 0))
  rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff]
  intro ε hε lam hlam
  rcases hϑ.triangle_lt hlam with ⟨s, hs, htri⟩
  rcases (pnsDoubleTendsto_iff.mp hy_lim) (ε / 2) (half_pos hε) s hs with ⟨n₀, hn₀⟩
  have hy_close : 1 - s < ϑ (y n₀ n₀ - β) (ε / 2) := hn₀ n₀ n₀ le_rfl le_rfl
  have hP := (mem_pnsRoughStatDoubleLimSet_iff.mp (hy_mem n₀ n₀)) (ε / 2) (half_pos hε) s hs
  refine hP.zero_of_subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp ⊢
  by_contra! hlt
  have htri_lt := htri (x p.1 p.2 - y n₀ n₀) (y n₀ n₀ - β) (by linarith) (half_pos hε).le
    hlt hy_close
  have hvec : (x p.1 p.2 - y n₀ n₀) + (y n₀ n₀ - β) = x p.1 p.2 - β := by abel
  have hrad : (r + ε / 2) + ε / 2 = r + ε := by ring
  rw [hvec, hrad] at htri_lt
  exact absurd htri_lt (not_lt.mpr hp)

/-- For every double sequence `x` and parameter `r : ℝ`, the `r`-rough statistical double limit set
`pnsRoughStatDoubleLimSet ϑ x r` is closed in `pnsTopology ϑ`. -/
theorem isClosed_pnsRoughStatDoubleLimSet (hϑ : IsProbabilisticNorm ϑ T)
    (x : ℕ → ℕ → X) (r : ℝ) :
    @IsClosed X (pnsTopology ϑ) (pnsRoughStatDoubleLimSet ϑ x r) := by
  refine (isClosed_iff_doubleSeq_tendsto hϑ).mpr fun y β hy hlim ↦ ?_
  refine pnsDoubleTendsto_mem_pnsRoughStatDoubleLimSet hϑ hy ?_
  exact (pnsDoubleTendsto_iff_pringsheimTendsto hϑ).mpr
    ((@DoubleSequence.pringsheimTendsto_iff X (pnsTopology ϑ) y β).mpr hlim)

/-- For every `r ≥ 0`, the `r`-rough statistical double limit set `pnsRoughStatDoubleLimSet ϑ x r`
is convex over `ℝ`. -/
theorem convex_pnsRoughStatDoubleLimSet (hϑ : IsProbabilisticNorm ϑ T)
    (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 ≤ r) :
    Convex ℝ (pnsRoughStatDoubleLimSet ϑ x r) := by
  rw [convex_iff_forall_pos]
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
  rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff] at hξ₁ hξ₂ ⊢
  intro ε hε lam hlam
  rcases hϑ.triangle_lt hlam with ⟨s, hs, htri⟩
  have hA := hξ₁ ε hε s hs
  have hB := hξ₂ ε hε s hs
  refine (hA.union_zero hB).zero_of_subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  by_contra! hnot
  have h1 : 1 - s < ϑ (a • (x p.1 p.2 - ξ₁)) (a * (r + ε)) := by
    have hpos : 0 < a * (r + ε) := mul_pos ha (by linarith)
    rw [hϑ.smul_apply a ha.ne' (x p.1 p.2 - ξ₁) hpos, abs_of_pos ha,
      mul_div_cancel_left₀ _ ha.ne']
    exact hnot.1
  have h2 : 1 - s < ϑ (b • (x p.1 p.2 - ξ₂)) (b * (r + ε)) := by
    have hpos : 0 < b * (r + ε) := mul_pos hb (by linarith)
    rw [hϑ.smul_apply b hb.ne' (x p.1 p.2 - ξ₂) hpos, abs_of_pos hb,
      mul_div_cancel_left₀ _ hb.ne']
    exact hnot.2
  have htri_lt := htri (a • (x p.1 p.2 - ξ₁)) (b • (x p.1 p.2 - ξ₂))
    (mul_pos ha (by linarith)).le (mul_pos hb (by linarith)).le h1 h2
  have hvec : a • (x p.1 p.2 - ξ₁) + b • (x p.1 p.2 - ξ₂) = x p.1 p.2 - (a • ξ₁ + b • ξ₂) := by
    calc
      a • (x p.1 p.2 - ξ₁) + b • (x p.1 p.2 - ξ₂)
          = (a + b) • x p.1 p.2 - (a • ξ₁ + b • ξ₂) := by
        rw [smul_sub, smul_sub, add_smul]
        abel
      _ = x p.1 p.2 - (a • ξ₁ + b • ξ₂) := by rw [hab, one_smul]
  have hrad : a * (r + ε) + b * (r + ε) = r + ε := by
    rw [← add_mul, hab, one_mul]
  rw [hvec, hrad] at htri_lt
  exact absurd htri_lt (not_lt.mpr hp)

/-- For `r > 0`, if there exists a double sequence `y` statistically convergent to `ξ` such that
`1 - lam < ϑ (x m n - y m n) r` holds for all `lam ∈ (0, 1)` and all `m, n`, then `x` converges
`r`-roughly statistically to `ξ`. -/
theorem pnsRoughStatDoubleTendsto_of_exists_pnsStatDoubleTendsto (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 < r) {ξ : X}
    (h : ∃ y : ℕ → ℕ → X, PnsStatDoubleTendsto ϑ y ξ ∧
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ m n : ℕ, 1 - lam < ϑ (x m n - y m n) r) :
    PnsRoughStatDoubleTendsto ϑ x r ξ := by
  rcases h with ⟨y, hy_tend, hy_close⟩
  rw [pnsRoughStatDoubleTendsto_iff]
  intro ε hε lam hlam
  rcases hϑ.triangle_lt hlam with ⟨s, hs, htri⟩
  refine ((pnsStatDoubleTendsto_iff.mp hy_tend) ε hε s hs).zero_of_subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp ⊢
  by_contra! hlt
  have htri_lt := htri (x p.1 p.2 - y p.1 p.2) (y p.1 p.2 - ξ) hr.le hε.le
    (hy_close s hs p.1 p.2) hlt
  rw [sub_add_sub_cancel] at htri_lt
  exact absurd htri_lt (not_lt.mpr hp)

/-- Probabilistic diameter bound: for `r > 0`, `m > 2`, and `lam ∈ (0, 1)`, any two `r`-rough
statistical double limits `x₁, x₂ ∈ pnsRoughStatDoubleLimSet ϑ x r` satisfy
`1 - lam < ϑ (x₁ - x₂) (m * r)`. -/
theorem one_sub_lt_of_mem_pnsRoughStatDoubleLimSet (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r : ℝ} (hr : 0 < r) {x₁ x₂ : X}
    (hx₁ : x₁ ∈ pnsRoughStatDoubleLimSet ϑ x r)
    (hx₂ : x₂ ∈ pnsRoughStatDoubleLimSet ϑ x r)
    {m lam : ℝ} (hm : 2 < m) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    1 - lam < ϑ (x₁ - x₂) (m * r) := by
  rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_iff] at hx₁ hx₂
  rcases hϑ.triangle_lt hlam with ⟨s, hs, htri⟩
  set ε : ℝ := m * r - 2 * r
  have hε_pos : 0 < ε := by
    have hmr : 2 * r < m * r := mul_lt_mul_of_pos_right hm hr
    dsimp only [ε]
    linarith
  have hP := hx₁ (ε / 2) (half_pos hε_pos) s hs
  have hQ := hx₂ (ε / 2) (half_pos hε_pos) s hs
  obtain ⟨p, hpP, hpQ⟩ := hP.exists_not_mem_and_not_mem_of_zero hQ
  rw [Set.mem_ofPred_eq, not_le] at hpP hpQ
  have hpP' : 1 - s < ϑ (x₁ - x p.1 p.2) (r + ε / 2) := by
    rw [hϑ.sub_comm]
    exact hpP
  have htri_lt := htri (x₁ - x p.1 p.2) (x p.1 p.2 - x₂) (by linarith) (by linarith) hpP' hpQ
  have hvec : (x₁ - x p.1 p.2) + (x p.1 p.2 - x₂) = x₁ - x₂ := by abel
  have hrad : (r + ε / 2) + (r + ε / 2) = m * r := by
    dsimp only [ε]
    ring
  rwa [hvec, hrad] at htri_lt

/-- Contrapositive diameter bound: for `r > 0`, `m > 2`, and `lam ∈ (0, 1)`, there do not exist
`x₁, x₂ ∈ pnsRoughStatDoubleLimSet ϑ x r` with `ϑ (x₁ - x₂) (m * r) ≤ 1 - lam`. -/
theorem not_exists_mem_pnsRoughStatDoubleLimSet_le (hϑ : IsProbabilisticNorm ϑ T)
    (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 < r) {m lam : ℝ}
    (hm : 2 < m) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ x₁ ∈ pnsRoughStatDoubleLimSet ϑ x r, ∃ x₂ ∈ pnsRoughStatDoubleLimSet ϑ x r,
      ϑ (x₁ - x₂) (m * r) ≤ 1 - lam := by
  rintro ⟨x₁, hx₁, x₂, hx₂, hle⟩
  exact absurd (one_sub_lt_of_mem_pnsRoughStatDoubleLimSet hϑ hr hx₁ hx₂ hm hlam)
    (not_lt.mpr hle)

end ProbabilisticNormSpace

/-! ### Statistical Boundedness Equivalence for the Heaviside Probabilistic Norm -/

section HeavisideBoundedness

/-- On any real normed space equipped with `heavisideProbNorm X`, a double sequence `x` is
statistically bounded if and only if `pnsRoughStatDoubleLimSet (heavisideProbNorm X) x r` is
nonempty for some `r > 0`. -/
theorem isPnsStatBounded_iff_exists_pos_nonempty_pnsRoughStatDoubleLimSet_heaviside
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : ℕ → ℕ → X) :
    IsPnsStatBounded (heavisideProbNorm X) x ↔
      ∃ r > 0, (pnsRoughStatDoubleLimSet (heavisideProbNorm X) x r).Nonempty := by
  refine ⟨fun h ↦ ?_,
    isPnsStatBounded_of_exists_pos_nonempty_pnsRoughStatDoubleLimSet
      (instIsProbabilisticNormHeavisideProbNormGodel X)⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases (isPnsStatBounded_iff).mp h (1 / 2) hhalf with ⟨G, hG, hden⟩
  have hunif : IsPnsUniformStatBounded (heavisideProbNorm X) x := by
    refine (isPnsUniformStatBounded_iff).mpr ⟨G, hG, fun lam hlam ↦ ?_⟩
    have heq : {p : ℕ × ℕ | heavisideProbNorm X (x p.1 p.2) G ≤ 1 - lam} =
        {p : ℕ × ℕ | heavisideProbNorm X (x p.1 p.2) G ≤ 1 - (1 / 2 : ℝ)} := by
      ext p
      simp only [Set.mem_ofPred_eq, ← not_lt,
        one_sub_lt_heavisideProbNorm_iff hlam, one_sub_lt_heavisideProbNorm_iff hhalf]
    rw [heq]
    exact hden
  rcases zero_mem_pnsRoughStatDoubleLimSet_of_isPnsUniformStatBounded
    (instIsProbabilisticNormHeavisideProbNormGodel X) hunif with ⟨r, hr, h0⟩
  exact ⟨r, hr, ⟨0, h0⟩⟩

end HeavisideBoundedness

end Papers.arxiv_2302_11142
