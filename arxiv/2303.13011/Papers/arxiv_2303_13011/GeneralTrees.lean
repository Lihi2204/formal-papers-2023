module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Wen-Guei Hu, Guan-Yu Lai,
   "The entropy structures of axial products on $\mathbb{N}^d$ and Trees", arXiv:2303.13011
   (v1), https://arxiv.org/abs/2303.13011v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_13011.Defs
public import Papers.arxiv_2303_13011.MarkovCayleyChain
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Operations

/-!
# Entropy of Full Axial Extensions on General Markov-Cayley Trees (`arXiv:2303.13011v1`, §4)

This module formalizes the second half of Section 4 (`banaxialextension.tex` lines 648--711) of:
Jung-Chao Ban, Wen-Guei Hu, and Guan-Yu Lai,
*"The entropy structures of axial products on $\mathbb{N}^d$ and Trees"*, `arXiv:2303.13011v1`.

## Main results

* **Theorem 4.3(1)** (`tendsto_sphere_div_ball_of_growthRate`,
  `markovCayleyEntropyLimsup_gt_subshiftEntropy1D_left`,
  `markovCayleyEntropyLimsup_gt_subshiftEntropy1D_right`, `theorem_4_3_part1`):
  for any Markov-Cayley tree $\mathcal{T}_M \subseteq \mathcal{T}_2$ whose sphere-growth rate
  $\gamma = \lim_{n \to \infty} \frac{|\mathcal{T}_{n+1}|}{|\mathcal{T}_n|} > 1$, the
  sphere-to-ball ratio satisfies
  $\lim_{n \to \infty} \frac{|\mathcal{T}_n|}{|\Delta_n|} = \frac{\gamma - 1}{\gamma} > 0$,
  and for any non-empty shift-invariant subshift $X \subseteq A^{\mathbb{N}}$ that is not a full
  shift on its active alphabet (i.e., $h(X) < \log |\mathcal{P}(\mathbb{Z}_1, X)|$, which holds
  automatically when $X$ is a proper subshift of $A^{\mathbb{N}}$ with
  $|\mathcal{P}(\mathbb{Z}_1, X)| = |A|$ or more generally whenever
  $\log |\mathcal{P}(\mathbb{Z}_1, X)| > h(X)$), we have
  $$h^{\mathcal{T}_M}(E \times X) > h(X) \qquad \text{and} \qquad
    h^{\mathcal{T}_M}(X \times E) > h(X).$$
  We also formalize the exact paper subtlety on the non-full-shift hypothesis: when $X$ is a proper
  subshift of $A^{\mathbb{N}}$ that is nevertheless a full shift on a strictly smaller subalphabet
  $B \subsetneq A$, one has $\log |\mathcal{P}(\mathbb{Z}_1, X)| = h(X)$ and
  $h^{\mathcal{T}_M}(E \times X) = h(X)$, whereas whenever $X$ is not a full shift on its active
  alphabet $\mathcal{P}(\mathbb{Z}_1, X)$ (so $\log |\mathcal{P}(\mathbb{Z}_1, X)| > h(X)$), the
  strict inequalities hold unconditionally for every $2 \times 2$ Markov-Cayley tree with
  $\gamma > 1$.
* **Theorem 4.3(2)** (`card_markovCayleySphere_upperTriangular`,
  `card_markovCayleyBall_upperTriangular`, `markovCayleyProjCard_upperTriangular_full_left`,
  `theorem_4_3_part2`): for the Markov-Cayley tree $\mathcal{G}_1 \subseteq \mathcal{T}_2$ with
  adjacency matrix $M = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, we have
  $|\mathcal{T}_n^{\mathcal{G}_1}| = n + 1$,
  $|\Delta_n^{\mathcal{G}_1}| = \frac{(n + 1)(n + 2)}{2}$,
  $\gamma = \lim_{n \to \infty} \frac{|\mathcal{T}_{n+1}^{\mathcal{G}_1}|}{|\mathcal{T}_n|} = 1$,
  $|\mathcal{P}(\Delta_n^{\mathcal{G}_1}, E \times X)| =
  \prod_{i=1}^{n+1} |\mathcal{P}(\mathbb{Z}_i, X)|$,
  and $h^{\mathcal{G}_1}(E \times X) = h(X)$ for every non-empty shift-invariant subshift
  $X \subseteq A^{\mathbb{N}}$ (and in particular for every SFT $X = X_A$ with primitive transition
  matrix $A$).
-/

public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology BigOperators

namespace Papers.arxiv_2303_13011

/-! ### 1. Topological entropy limsup and subadditivity bounds -/

/-- The upper topological entropy
$h^{\mathcal{T}}(X_1 \times \dots \times X_d) = \limsup_{n \to \infty}
\frac{\log |\mathcal{P}(\Delta_n^{\mathcal{T}}, X_1 \times \dots \times X_d)|}
{|\Delta_n^{\mathcal{T}}|}$
on a Markov-Cayley tree $\mathcal{T}$ (`banaxialextension.tex` line 663). -/
@[nolint defsWithUnderscore]
def markovCayleyEntropyLimsup {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) : ℝ :=
  Filter.limsup (markovCayleyEntropyRatio M X) atTop

/-- Definitional expansion of `markovCayleyEntropyLimsup`. -/
theorem markovCayleyEntropyLimsup_def {d : ℕ} {A : Type*} (M : Matrix (Fin d) (Fin d) ℕ)
    (X : Fin d → Set (ℕ → A)) :
    markovCayleyEntropyLimsup M X = Filter.limsup (markovCayleyEntropyRatio M X) atTop := by rfl

/-- If `HasMarkovCayleyEntropy M X h`, then `markovCayleyEntropyLimsup M X = h`. -/
theorem HasMarkovCayleyEntropy.markovCayleyEntropyLimsup_eq {d : ℕ} {A : Type*}
    {M : Matrix (Fin d) (Fin d) ℕ} {X : Fin d → Set (ℕ → A)} {h : ℝ}
    (hX : HasMarkovCayleyEntropy M X h) :
    markovCayleyEntropyLimsup M X = h := by
  rw [markovCayleyEntropyLimsup_def]
  rw [hasMarkovCayleyEntropy_def] at hX
  exact hX.limsup_eq

/-- For any non-empty shift-invariant $1$-dimensional shift space $X \subseteq A^{\mathbb{N}}$
over a finite alphabet $A$, the $1$-dimensional topological entropy limit exists and equals
$\inf_{n \ge 1} \frac{\log |\mathcal{P}(\mathbb{Z}_n, X)|}{n}$. -/
theorem tendsto_log_wordComplexity_div_subshiftEntropy1D {A : Type*} [Finite A]
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    Tendsto (fun n : ℕ ↦ Real.log (wordComplexity X (n + 1)) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (subshiftEntropy1D X)) := by
  cases nonempty_fintype A; classical
  have hlim := tendsto_log_wordComplexity_div hX hinv
  have hcomp : Tendsto (fun n : ℕ ↦ Real.log (wordComplexity X (n + 1)) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / (n : ℝ)) '' Ici 1))) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have heq : subshiftEntropy1D X =
      sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / (n : ℝ)) '' Ici 1) := by
    rw [subshiftEntropy1D_def]
    exact hcomp.limUnder_eq
  rw [heq]
  exact hcomp

/-- **Subadditivity lower bound** (`banaxialextension.tex` line 667): for any non-empty
shift-invariant $1$-dimensional shift space $X \subseteq A^{\mathbb{N}}$ over a finite alphabet
$A$ and every $m \ge 1$,
$$m \cdot h(X) \le \log |\mathcal{P}(\mathbb{Z}_m, X)|.$$ -/
theorem mul_subshiftEntropy1D_le_log_wordComplexity {A : Type*} [Finite A]
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X)
    {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * subshiftEntropy1D X ≤ Real.log (wordComplexity X m) := by
  cases nonempty_fintype A; classical
  have hlim := tendsto_log_wordComplexity_div hX hinv
  have hcomp := hlim.comp (tendsto_add_atTop_nat 1)
  have heq : subshiftEntropy1D X =
      sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / (n : ℝ)) '' Ici 1) := by
    rw [subshiftEntropy1D_def]
    exact hcomp.limUnder_eq
  rw [heq]
  have hbdd : BddBelow ((fun n : ℕ ↦ Real.log (wordComplexity X n) / (n : ℝ)) '' Ici 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, _, rfl⟩
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hle :
      sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / (n : ℝ)) '' Ici 1) ≤
        Real.log (wordComplexity X m) / (m : ℝ) :=
    csInf_le hbdd ⟨m, hm, rfl⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rwa [le_div_iff₀ hm_pos, mul_comm] at hle

/-- If a non-empty shift-invariant shift space $X \subseteq A^{\mathbb{N}}$ over a finite alphabet
$A$ has a forbidden word of length $L \ge 1$ whose letters all appear in
$\mathcal{P}(\mathbb{Z}_1, X)$, then $h(X) < \log |\mathcal{P}(\mathbb{Z}_1, X)|$
(`banaxialextension.tex` line 672). -/
theorem subshiftEntropy1D_lt_log_wordComplexity_one_of_forbidden {A : Type*} [Finite A]
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X)
    {L : ℕ} (hL : 1 ≤ L) (w₀ : Fin L → A)
    (hw₀_letters : ∀ j : Fin L, (fun _ : Fin 1 ↦ w₀ j) ∈ prefixBlocks X 1)
    (hw₀_notMem : w₀ ∉ prefixBlocks X L) :
    subshiftEntropy1D X < Real.log (wordComplexity X 1) := by
  cases nonempty_fintype A; classical
  have hlt_card : wordComplexity X L < wordComplexity X 1 ^ L := by
    let α1 := {a : A // (fun _ : Fin 1 ↦ a) ∈ prefixBlocks X 1}
    have hcard_α1 : Fintype.card α1 = wordComplexity X 1 := by
      rw [wordComplexity_def, Nat.card_eq_fintype_card]
      refine Fintype.card_congr
        { toFun := fun a ↦ ⟨fun _ ↦ a.1, a.2⟩
          invFun := fun b ↦ ⟨b.1 0, by
            convert b.2 using 1; ext i; rw [Fin.eq_zero i]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun b ↦ Subtype.ext <| funext fun i ↦ by rw [Fin.eq_zero i] }
    have hsub : ∀ w : prefixBlocks X L, ∀ j : Fin L,
        (fun _ : Fin 1 ↦ w.1 j) ∈ prefixBlocks X 1 := by
      intro w j
      rcases mem_prefixBlocks_iff.mp w.2 with ⟨x, hx, hxw⟩
      refine mem_prefixBlocks_iff.mpr ⟨shift j.1 x, mapsTo_shift_of_mapsTo_one hinv j.1 hx, ?_⟩
      ext k
      rw [Fin.eq_zero k, shift_apply, Fin.val_zero, add_zero]
      exact congrFun hxw j
    let embed : prefixBlocks X L → (Fin L → α1) :=
      fun w j ↦ ⟨w.1 j, hsub w j⟩
    have hinj : Function.Injective embed := by
      intro w₁ w₂ heq
      apply Subtype.ext
      ext j
      exact congrArg Subtype.val (congrFun heq j)
    let w₀' : Fin L → α1 := fun j ↦ ⟨w₀ j, hw₀_letters j⟩
    have hnotmem : w₀' ∉ Set.range embed := by
      rintro ⟨w, hw⟩
      have hEq : w.1 = w₀ := funext fun j ↦ congrArg Subtype.val (congrFun hw j)
      exact hw₀_notMem (hEq ▸ w.2)
    have hlt_ft : Fintype.card (prefixBlocks X L) < Fintype.card (Fin L → α1) := by
      rw [← Set.card_range_of_injective hinj]
      refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
      intro hsurj
      rcases hsurj w₀' with ⟨⟨_, hmem⟩, rfl⟩
      exact hnotmem hmem
    rw [wordComplexity_def, Nat.card_eq_fintype_card]
    simpa [Fintype.card_fun, Fintype.card_fin, hcard_α1] using hlt_ft
  have hposL : 0 < wordComplexity X L := (wordComplexity_pos_iff (n := L)).mpr hX
  have hlog_lt : Real.log (wordComplexity X L) < (L : ℝ) * Real.log (wordComplexity X 1) := by
    calc
      Real.log (wordComplexity X L) < Real.log ((wordComplexity X 1 ^ L : ℕ) : ℝ) :=
        Real.log_lt_log (Nat.cast_pos.mpr hposL) (Nat.cast_lt.mpr hlt_card)
      _ = (L : ℝ) * Real.log (wordComplexity X 1) := by rw [Nat.cast_pow, Real.log_pow]
  have hle := mul_subshiftEntropy1D_le_log_wordComplexity hX hinv hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith

/-! ### 2. Sphere-to-ball growth ratio and branching fraction on $\mathcal{T}_M$ -/

/-- The **2-branching count** at level $n$ of a Markov-Cayley tree $\mathcal{T}_M \subseteq
\mathcal{T}_2$: the number of vertices $g \in \mathcal{T}_n$ having both children
$g f_0, g f_1 \in \mathcal{T}_{n+1}$ (`banaxialextension.tex` lines 655, 659). -/
@[nolint defsWithUnderscore]
def markovCayleyTwoBranchCount (M : Matrix (Fin 2) (Fin 2) ℕ) (n : ℕ) : ℕ :=
  ((markovCayleySphere M n).filter fun g ↦
    g * FreeMonoid.of 0 ∈ markovCayleySphere M (n + 1) ∧
    g * FreeMonoid.of 1 ∈ markovCayleySphere M (n + 1)).card

/-- The **2-branching ratio** $p_n = \frac{|\{g \in \mathcal{T}_n : g f_0, g f_1 \in
\mathcal{T}_{n+1}\}|}{|\mathcal{T}_n|}$ at level $n$ (`banaxialextension.tex` line 655). -/
@[nolint defsWithUnderscore]
def markovCayleyTwoBranchRatio (M : Matrix (Fin 2) (Fin 2) ℕ) (n : ℕ) : ℝ :=
  (markovCayleyTwoBranchCount M n : ℝ) / ((markovCayleySphere M n).card : ℝ)

private theorem sphere_succ_le_sphere_add_twoBranchCount (M : Matrix (Fin 2) (Fin 2) ℕ) (n : ℕ) :
    (markovCayleySphere M (n + 1)).card ≤
      (markovCayleySphere M n).card + markovCayleyTwoBranchCount M n := by
  let S := markovCayleySphere M n
  let childCount : FreeMonoid (Fin 2) → ℕ := fun g ↦
    (if g * FreeMonoid.of 0 ∈ markovCayleySphere M (n + 1) then 1 else 0) +
    (if g * FreeMonoid.of 1 ∈ markovCayleySphere M (n + 1) then 1 else 0)
  have hcard_eq : (markovCayleySphere M (n + 1)).card = ∑ g ∈ S, childCount g := by
    have hsplit :
        markovCayleySphere M (n + 1) =
          (S.filter (fun g ↦ g * FreeMonoid.of 0 ∈ markovCayleySphere M (n + 1))).image
            (· * FreeMonoid.of 0) ∪
          (S.filter (fun g ↦ g * FreeMonoid.of 1 ∈ markovCayleySphere M (n + 1))).image
            (· * FreeMonoid.of 1) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hw
        have hlen := (mem_markovCayleySphere.mp hw).1
        have hmc := (mem_markovCayleySphere.mp hw).2
        have hne : w.toList ≠ [] := by intro h; rw [h] at hlen; contradiction
        rcases List.eq_nil_or_concat w.toList with hnil | ⟨init, a, hsnoc⟩
        · exact absurd hnil hne
        · rw [List.concat_eq_append] at hsnoc
          have hw_eq : FreeMonoid.ofList init * FreeMonoid.of a = w := by
            apply FreeMonoid.ext; simpa [FreeMonoid.toList_mul] using hsnoc.symm
          have hinit_mem : FreeMonoid.ofList init ∈ S := by
            rw [mem_markovCayleySphere]
            have hlen_init : init.length = n := by
              have h0 := congrArg List.length hsnoc
              rw [hlen, List.length_append, List.length_singleton] at h0
              omega
            refine ⟨by simpa using hlen_init, ?_⟩
            have hmul : IsMarkovCayleyWord M (FreeMonoid.ofList init * FreeMonoid.of a) := by
              rw [hw_eq]; exact hmc
            exact isMarkovCayleyWord_of_mul hmul
          fin_cases a
          · left
            have hw0 : FreeMonoid.ofList init * FreeMonoid.of 0 = w := hw_eq
            exact ⟨FreeMonoid.ofList init, ⟨hinit_mem, by rwa [hw0]⟩, hw0⟩
          · right
            have hw1 : FreeMonoid.ofList init * FreeMonoid.of 1 = w := hw_eq
            exact ⟨FreeMonoid.ofList init, ⟨hinit_mem, by rwa [hw1]⟩, hw1⟩
      · rintro (⟨g, ⟨_, hg⟩, rfl⟩ | ⟨g, ⟨_, hg⟩, rfl⟩) <;> exact hg
    have hdisj :
        Disjoint
          ((S.filter (fun g ↦ g * FreeMonoid.of 0 ∈ markovCayleySphere M (n + 1))).image
            (· * FreeMonoid.of 0))
          ((S.filter (fun g ↦ g * FreeMonoid.of 1 ∈ markovCayleySphere M (n + 1))).image
            (· * FreeMonoid.of 1)) := by
      rw [Finset.disjoint_left]
      intro w hw0 hw1
      rcases Finset.mem_image.mp hw0 with ⟨g0, _, rfl⟩
      rcases Finset.mem_image.mp hw1 with ⟨g1, _, heq⟩
      have hlist : g0.toList ++ [0] = g1.toList ++ [1] := by
        simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList heq.symm
      have hlast := congrArg List.getLast? hlist
      rw [List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_append_of_ne_nil _ (by simp)] at hlast
      simp at hlast
    have hinj0 : Function.Injective (fun g : FreeMonoid (Fin 2) ↦ g * FreeMonoid.of 0) := by
      intro g1 g2 h
      apply FreeMonoid.ext
      have hl : g1.toList ++ [0] = g2.toList ++ [0] := by
        simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList h
      exact List.append_inj_left' hl rfl
    have hinj1 : Function.Injective (fun g : FreeMonoid (Fin 2) ↦ g * FreeMonoid.of 1) := by
      intro g1 g2 h
      apply FreeMonoid.ext
      have hl : g1.toList ++ [1] = g2.toList ++ [1] := by
        simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList h
      exact List.append_inj_left' hl rfl
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj0,
      Finset.card_image_of_injective _ hinj1]
    simp only [childCount, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  rw [hcard_eq]
  have hle :
      ∑ g ∈ S, childCount g ≤
        ∑ g ∈ S,
          (1 + if g * FreeMonoid.of 0 ∈ markovCayleySphere M (n + 1) ∧
              g * FreeMonoid.of 1 ∈ markovCayleySphere M (n + 1) then 1 else 0) := by
    refine Finset.sum_le_sum fun g _ ↦ ?_
    dsimp only [childCount]
    by_cases h0 : g * FreeMonoid.of 0 ∈ markovCayleySphere M (n + 1) <;>
      by_cases h1 : g * FreeMonoid.of 1 ∈ markovCayleySphere M (n + 1) <;>
      simp [h0, h1]
  refine le_trans hle ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole,
    Nat.cast_id]
  rfl

/-- Lower bound on the 2-branching ratio in terms of the sphere growth ratio
(`banaxialextension.tex` line 655):
$$\frac{|\mathcal{T}_{n+1}|}{|\mathcal{T}_n|} - 1 \le p_n.$$ -/
theorem sphere_ratio_sub_one_le_twoBranchRatio (M : Matrix (Fin 2) (Fin 2) ℕ) (n : ℕ)
    (hpos : 0 < (markovCayleySphere M n).card) :
    ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ) - 1 ≤
      markovCayleyTwoBranchRatio M n := by
  have hnat := sphere_succ_le_sphere_add_twoBranchCount M n
  have hreal : ((markovCayleySphere M (n + 1)).card : ℝ) ≤
      ((markovCayleySphere M n).card : ℝ) + (markovCayleyTwoBranchCount M n : ℝ) := by
    exact_mod_cast hnat
  have hden : (0 : ℝ) < ((markovCayleySphere M n).card : ℝ) := Nat.cast_pos.mpr hpos
  rw [markovCayleyTwoBranchRatio, sub_le_iff_le_add]
  have h1 : (markovCayleyTwoBranchCount M n : ℝ) / ((markovCayleySphere M n).card : ℝ) + 1 =
      ((markovCayleyTwoBranchCount M n : ℝ) + ((markovCayleySphere M n).card : ℝ)) /
        ((markovCayleySphere M n).card : ℝ) := by
    field_simp [hden.ne']
  rw [h1, div_le_div_iff_of_pos_right hden]
  linarith

/-- Lower bound on the number of length-$1$ chains in $\Delta_n^{\mathcal{T}_M}$ for $E \times X$
(and symmetrically for $X \times E$, `banaxialextension.tex` line 659):
for every $n \ge 1$ and $c \in \mathrm{Fin}\ 2$, every 2-branching vertex $g \in \mathcal{T}_{n-1}$
produces a distinct chain root $g f_{1-c} \in \mathcal{T}_n$ of chain length $1$. -/
theorem twoBranchCount_le_card_unitChains (M : Matrix (Fin 2) (Fin 2) ℕ) (c : Fin 2)
    {n : ℕ} (hn : 1 ≤ n) :
    markovCayleyTwoBranchCount M (n - 1) ≤
      ((markovCayleyChainRoots M c n).filter fun u ↦
        markovCayleyChainLen M c n u = 1).card := by
  let c' : Fin 2 := if c = 0 then 1 else 0
  have hc'_ne : c' ≠ c := by fin_cases c <;> decide
  have hchild : ∀ g : FreeMonoid (Fin 2),
      (g * FreeMonoid.of 0 ∈ markovCayleySphere M n ∧
        g * FreeMonoid.of 1 ∈ markovCayleySphere M n) →
      g * FreeMonoid.of c' ∈ markovCayleySphere M n := by
    intro g hg
    fin_cases c <;> [exact hg.2; exact hg.1]
  refine Finset.card_le_card_of_injOn (fun g ↦ g * FreeMonoid.of c') ?_ ?_
  · intro g hg
    rw [Finset.mem_coe, Finset.mem_filter] at hg
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub] at hg
    have hmem_sp : g * FreeMonoid.of c' ∈ markovCayleySphere M n := hchild g hg.2
    have hlen : (g * FreeMonoid.of c').toList.length = n := (mem_markovCayleySphere.mp hmem_sp).1
    have hmc : IsMarkovCayleyWord M (g * FreeMonoid.of c') := (mem_markovCayleySphere.mp hmem_sp).2
    have hroot : g * FreeMonoid.of c' ∈ markovCayleyChainRoots M c n := by
      rw [mem_markovCayleyChainRoots, mem_markovCayleyBall]
      refine ⟨⟨le_of_eq hlen, hmc⟩, ?_⟩
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.getLast?_append_of_ne_nil _ (by simp)]
      simpa using hc'_ne
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨hroot, ?_⟩
    have hnot1 : (g * FreeMonoid.of c') * (FreeMonoid.of c) ^ 1 ∉ markovCayleyBall M n := by
      rw [mem_markovCayleyBall]
      rintro ⟨hlen1, _⟩
      rw [pow_one, FreeMonoid.toList_mul, List.length_append, hlen, FreeMonoid.toList_of,
        List.length_singleton] at hlen1
      omega
    have hle1 : markovCayleyChainLen M c n (g * FreeMonoid.of c') ≤ 1 :=
      not_lt.mp (mt (mul_pow_mem_markovCayleyBall_iff M c n _ 1).mpr hnot1)
    have hge1 : 1 ≤ markovCayleyChainLen M c n (g * FreeMonoid.of c') :=
      (markovCayleyChainLen_bounds hroot).1
    exact le_antisymm hle1 hge1
  · intro g1 _ g2 _ heq
    apply FreeMonoid.ext
    have hl : g1.toList ++ [c'] = g2.toList ++ [c'] := by
      simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList heq
    exact List.append_inj_left' hl rfl

/-- **Sphere-to-ball growth ratio lemma** (`banaxialextension.tex` lines 673--687):
if a sequence $s : \mathbb{N} \to \mathbb{R}$ of eventually positive real numbers satisfies
$\lim_{n \to \infty} \frac{s(n + 1)}{s(n)} = \gamma > 1$, then
$$\lim_{n \to \infty} \frac{s(n)}{\sum_{k=0}^n s(k)} = \frac{\gamma - 1}{\gamma}.$$ -/
theorem tendsto_term_div_partialSum_of_ratio_gt_one {s : ℕ → ℝ} {γ : ℝ}
    (hγ : 1 < γ) (hpos : ∀ n, 0 < s n)
    (hratio : Tendsto (fun n : ℕ ↦ s (n + 1) / s n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ ↦ s n / ∑ k ∈ Finset.range (n + 1), s k)
      atTop (𝓝 ((γ - 1) / γ)) := by
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hinv_ratio : Tendsto (fun n : ℕ ↦ s n / s (n + 1)) atTop (𝓝 (1 / γ)) := by
    have h0 := hratio.inv₀ hγ_pos.ne'
    simpa [inv_div, one_div] using h0
  -- Equivalently, show `(∑_{k=0}^n s k) / s n → γ / (γ - 1)`.
  have hrec : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), s k) / s n)
      atTop (𝓝 (γ / (γ - 1))) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    -- Choose ε > 0 small enough that `1/(1 - (1/γ + ε))` and `1/(1 - (1/γ - ε))` are within `δ/2`.
    have h1g_lt : 1 / γ < 1 := by rw [div_lt_one hγ_pos]; exact hγ
    have h1g_pos : 0 < 1 / γ := one_div_pos.mpr hγ_pos
    have hgap : 0 < 1 - 1 / γ := sub_pos.mpr h1g_lt
    -- Pick ε with `0 < ε < min (1 / (2 * γ)) ((1 - 1 / γ) / 2)` and tight enough for δ.
    let c₀ : ℝ := (1 - 1 / γ) / 2
    have hc₀_pos : 0 < c₀ := half_pos hgap
    let ε : ℝ := min (min (1 / (2 * γ)) (c₀ / 2)) (δ * c₀ ^ 2 / 4)
    have hε_pos : 0 < ε := by
      refine lt_min (lt_min ?_ (half_pos hc₀_pos)) (by positivity)
      exact one_div_pos.mpr (by positivity)
    have hε_le_half_gap : ε ≤ c₀ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hε_lt_1g : ε < 1 / γ := by
      have h1 : ε ≤ 1 / (2 * γ) := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : 1 / (2 * γ) < 1 / γ := by
        rw [div_lt_div_iff₀ (by positivity) hγ_pos]; linarith
      exact lt_of_le_of_lt h1 h2
    have hε_le_δ : ε ≤ δ * c₀ ^ 2 / 4 := min_le_right _ _
    let q_hi : ℝ := 1 / γ + ε
    let q_lo : ℝ := 1 / γ - ε
    have hq_lo_pos : 0 < q_lo := sub_pos.mpr hε_lt_1g
    have hq_hi_lt : q_hi < 1 := by
      dsimp [q_hi, c₀] at hε_le_half_gap ⊢; linarith
    have h1_sub_hi : c₀ ≤ 1 - q_hi := by
      dsimp [q_hi, c₀] at hε_le_half_gap ⊢; linarith
    have h1_sub_lo : c₀ ≤ 1 - q_lo := by
      dsimp [q_lo, c₀] at hε_le_half_gap ⊢; linarith
    have h1_sub_1g : c₀ ≤ 1 - 1 / γ := by dsimp [c₀]; linarith
    -- Find M such that for all k ≥ M, `q_lo ≤ s k / s (k + 1) ≤ q_hi`.
    rw [Metric.tendsto_atTop] at hinv_ratio
    obtain ⟨M, hM⟩ := hinv_ratio ε hε_pos
    have hstep : ∀ k ≥ M, q_lo ≤ s k / s (k + 1) ∧ s k / s (k + 1) ≤ q_hi := by
      intro k hk
      have hdist := hM k hk
      rw [Real.dist_eq, abs_lt] at hdist
      exact ⟨by dsimp [q_lo]; linarith, by dsimp [q_hi]; linarith⟩
    -- Induction on `d`: for `n ≥ M`, `q_lo ^ d ≤ s (n - d) / s n ≤ q_hi ^ d` when `n - d ≥ M`.
    have hpow_bounds : ∀ d : ℕ, ∀ m ≥ M,
        q_lo ^ d ≤ s m / s (m + d) ∧ s m / s (m + d) ≤ q_hi ^ d := by
      intro d
      induction d with
      | zero =>
        intro m _
        simp [div_self (hpos m).ne']
      | succ d ih =>
        intro m hm
        have hih := ih m hm
        have hst := hstep (m + d) (by omega)
        have hmul_eq : s m / s (m + (d + 1)) = (s m / s (m + d)) * (s (m + d) / s (m + d + 1)) := by
          have hne := (hpos (m + d)).ne'
          have hadd : m + (d + 1) = m + d + 1 := by omega
          rw [hadd, div_mul_div_cancel₀ hne]
        rw [hmul_eq, pow_succ, pow_succ]
        refine ⟨mul_le_mul hih.1 hst.1 hq_lo_pos.le (div_nonneg (hpos _).le (hpos _).le),
          mul_le_mul hih.2 hst.2 (div_nonneg (hpos _).le (hpos _).le)
            (pow_nonneg (by positivity) _)⟩
    -- Tail of prefix sum `∑_{k < M} s k / s n ≤ (∑_{k < M} s k / s M) * q_hi ^ (n - M) → 0`
    -- and geometric remainder `q_lo ^ (n - M + 1) / (1 - q_lo) → 0`.
    let C_pref : ℝ := (∑ k ∈ Finset.range M, s k) / s M
    have hC_nonneg : 0 ≤ C_pref :=
      div_nonneg (Finset.sum_nonneg fun k _ ↦ (hpos k).le) (hpos M).le
    have hq_hi_tendsto : Tendsto (fun t : ℕ ↦ C_pref * q_hi ^ t) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_hi_lt).const_mul C_pref
      simpa using h0
    have hq_lo_tendsto : Tendsto (fun t : ℕ ↦ q_lo ^ (t + 1) / (1 - q_lo)) atTop (𝓝 0) := by
      have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_lo_pos.le
        (lt_trans (by dsimp [q_lo, q_hi]; linarith) hq_hi_lt)).comp
          (tendsto_add_atTop_nat 1)).div_const (1 - q_lo)
      simpa using h0
    rw [Metric.tendsto_atTop] at hq_hi_tendsto hq_lo_tendsto
    obtain ⟨T1, hT1⟩ := hq_hi_tendsto (δ / 2) (half_pos hδ)
    obtain ⟨T2, hT2⟩ := hq_lo_tendsto (δ / 2) (half_pos hδ)
    refine ⟨M + max T1 T2, fun n hn ↦ ?_⟩
    have hnM : M ≤ n := by omega
    have ht1 : T1 ≤ n - M := by omega
    have ht2 : T2 ≤ n - M := by omega
    have hsplit_sum :
        (∑ k ∈ Finset.range (n + 1), s k) / s n =
          (∑ k ∈ Finset.range M, s k) / s n +
          ∑ d ∈ Finset.range (n - M + 1), s (n - d) / s n := by
      have hrange :
          ∑ k ∈ Finset.range (n + 1), s k =
            ∑ k ∈ Finset.range M, s k + ∑ d ∈ Finset.range (n - M + 1), s (n - d) := by
        have h1 : Finset.range (n + 1) = Finset.range M ∪ Finset.Ico M (n + 1) := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range M) (Finset.Ico M (n + 1)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
        rw [h1, Finset.sum_union hdisj]
        congr 1
        show ∑ k ∈ Finset.Ico M (n + 1), s k = ∑ d ∈ Finset.range (n - M + 1), s (n - d)
        refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro d hd; rw [Finset.mem_range] at hd
          exact ⟨n - d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Ico] at hk
          congr 1; omega
      rw [hrange, add_div]
      congr 1
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
    have htail_hi :
        ∑ d ∈ Finset.range (n - M + 1), s (n - d) / s n ≤ 1 / (1 - q_hi) := by
      have hterm : ∑ d ∈ Finset.range (n - M + 1), s (n - d) / s n ≤
          ∑ d ∈ Finset.range (n - M + 1), q_hi ^ d := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [Finset.mem_range] at hd
        have hb := (hpow_bounds d (n - d) (by omega)).2
        have hadd : n - d + d = n := by omega
        rwa [hadd] at hb
      have hgeom : ∑ d ∈ Finset.range (n - M + 1), q_hi ^ d =
          (1 - q_hi ^ (n - M + 1)) / (1 - q_hi) := by
        have h := geom_sum_mul q_hi (n - M + 1)
        have hne : (1 : ℝ) - q_hi ≠ 0 := by linarith
        field_simp [hne]; linarith
      have hpow_nonneg : 0 ≤ q_hi ^ (n - M + 1) := pow_nonneg (by positivity) _
      have h1_sub_pos : 0 < 1 - q_hi := by linarith
      calc
        ∑ d ∈ Finset.range (n - M + 1), s (n - d) / s n
          ≤ (1 - q_hi ^ (n - M + 1)) / (1 - q_hi) := hgeom ▸ hterm
        _ ≤ 1 / (1 - q_hi) := div_le_div_of_nonneg_right (by linarith) h1_sub_pos.le
    have htail_lo :
        1 / (1 - q_lo) - q_lo ^ (n - M + 1) / (1 - q_lo) ≤
          ∑ d ∈ Finset.range (n - M + 1), s (n - d) / s n := by
      have hterm : ∑ d ∈ Finset.range (n - M + 1), q_lo ^ d ≤
          ∑ d ∈ Finset.range (n - M + 1), s (n - d) / s n := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [Finset.mem_range] at hd
        have hb := (hpow_bounds d (n - d) (by omega)).1
        have hadd : n - d + d = n := by omega
        rwa [hadd] at hb
      have hgeom : ∑ d ∈ Finset.range (n - M + 1), q_lo ^ d =
          (1 - q_lo ^ (n - M + 1)) / (1 - q_lo) := by
        have h := geom_sum_mul q_lo (n - M + 1)
        have hne : (1 : ℝ) - q_lo ≠ 0 := by linarith
        field_simp [hne]; linarith
      rw [← sub_div, ← hgeom]
      exact hterm
    have hpref_nonneg : 0 ≤ (∑ k ∈ Finset.range M, s k) / s n :=
      div_nonneg (Finset.sum_nonneg fun k _ ↦ (hpos k).le) (hpos n).le
    have hpref_le : (∑ k ∈ Finset.range M, s k) / s n ≤ C_pref * q_hi ^ (n - M) := by
      have hb := (hpow_bounds (n - M) M (le_refl M)).2
      have hadd : M + (n - M) = n := by omega
      rw [hadd] at hb
      have heq : (∑ k ∈ Finset.range M, s k) / s n = C_pref * (s M / s n) := by
        dsimp [C_pref]
        rw [div_mul_div_cancel₀ (hpos M).ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hb hC_nonneg
    have hpref_small : C_pref * q_hi ^ (n - M) < δ / 2 := by
      have h := hT1 (n - M) ht1
      have hnn : 0 ≤ C_pref * q_hi ^ (n - M) :=
        mul_nonneg hC_nonneg (pow_nonneg (by positivity) _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
      exact h
    have hrem_small : q_lo ^ (n - M + 1) / (1 - q_lo) < δ / 2 := by
      have h := hT2 (n - M) ht2
      have hpos_r : 0 ≤ q_lo ^ (n - M + 1) / (1 - q_lo) :=
        div_nonneg (pow_nonneg hq_lo_pos.le _) (by linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos_r] at h
      exact h
    have htarget : γ / (γ - 1) = 1 / (1 - 1 / γ) := by
      have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
      field_simp [hγ_pos.ne', hγ1]
    have hhi_diff : 1 / (1 - q_hi) - 1 / (1 - 1 / γ) ≤ δ / 2 := by
      have hne1 : 1 - q_hi ≠ 0 := by linarith
      have hne2 : 1 - 1 / γ ≠ 0 := by linarith
      have hdiff : 1 / (1 - q_hi) - 1 / (1 - 1 / γ) = ε / ((1 - q_hi) * (1 - 1 / γ)) := by
        rw [div_sub_div _ _ hne1 hne2]
        congr 1; dsimp [q_hi]; ring
      rw [hdiff]
      have hprod_ge : c₀ ^ 2 ≤ (1 - q_hi) * (1 - 1 / γ) := by
        rw [sq]; exact mul_le_mul h1_sub_hi h1_sub_1g hc₀_pos.le (by linarith)
      calc
        ε / ((1 - q_hi) * (1 - 1 / γ)) ≤ ε / c₀ ^ 2 :=
          div_le_div_of_nonneg_left hε_pos.le (pow_pos hc₀_pos 2) hprod_ge
        _ ≤ (δ * c₀ ^ 2 / 4) / c₀ ^ 2 :=
          div_le_div_of_nonneg_right hε_le_δ (pow_nonneg hc₀_pos.le 2)
        _ = δ / 4 := by field_simp [hc₀_pos.ne']
        _ ≤ δ / 2 := by linarith
    have hlo_diff : 1 / (1 - 1 / γ) - 1 / (1 - q_lo) ≤ δ / 2 := by
      have hne1 : 1 - q_lo ≠ 0 := by linarith
      have hne2 : 1 - 1 / γ ≠ 0 := by linarith
      have hdiff : 1 / (1 - 1 / γ) - 1 / (1 - q_lo) = ε / ((1 - 1 / γ) * (1 - q_lo)) := by
        rw [div_sub_div _ _ hne2 hne1]
        congr 1; dsimp [q_lo]; ring
      rw [hdiff]
      have hprod_ge : c₀ ^ 2 ≤ (1 - 1 / γ) * (1 - q_lo) := by
        rw [sq]; exact mul_le_mul h1_sub_1g h1_sub_lo hc₀_pos.le (by linarith)
      calc
        ε / ((1 - 1 / γ) * (1 - q_lo)) ≤ ε / c₀ ^ 2 :=
          div_le_div_of_nonneg_left hε_pos.le (pow_pos hc₀_pos 2) hprod_ge
        _ ≤ (δ * c₀ ^ 2 / 4) / c₀ ^ 2 :=
          div_le_div_of_nonneg_right hε_le_δ (pow_nonneg hc₀_pos.le 2)
        _ = δ / 4 := by field_simp [hc₀_pos.ne']
        _ ≤ δ / 2 := by linarith
    rw [Real.dist_eq, abs_lt, hsplit_sum, htarget]
    constructor <;> linarith
  have hlim_ne : γ / (γ - 1) ≠ 0 := div_ne_zero hγ_pos.ne' (sub_ne_zero.mpr hγ.ne')
  have hinv := hrec.inv₀ hlim_ne
  rw [inv_div] at hinv
  refine hinv.congr fun n ↦ ?_
  exact inv_div _ _

private theorem card_markovCayleySphere_pos_of_growthRate_gt_one {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℕ) {γ : ℝ} (hγ : 1 < γ)
    (hratio : Tendsto
      (fun n : ℕ ↦ ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ))
      atTop (𝓝 γ)) :
    ∀ n : ℕ, 0 < (markovCayleySphere M n).card := by
  intro m
  by_contra hm
  have hcard0 : (markovCayleySphere M m).card = 0 := Nat.eq_zero_of_not_pos hm
  have hemp : ∀ n ≥ m, (markovCayleySphere M n).card = 0 := by
    intro n hnm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rcases mem_markovCayleySphere.mp hw with ⟨hlen, hmc⟩
    let u : FreeMonoid (Fin d) := FreeMonoid.ofList (w.toList.take m)
    let v : FreeMonoid (Fin d) := FreeMonoid.ofList (w.toList.drop m)
    have hmul : u * v = w := by
      apply FreeMonoid.ext
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
        List.take_append_drop]
    have hu_mc : IsMarkovCayleyWord M u := isMarkovCayleyWord_of_mul (hmul.symm ▸ hmc)
    have hu_len : u.toList.length = m := by
      rw [FreeMonoid.toList_ofList, List.length_take, hlen, Nat.min_eq_left hnm]
    have hu_mem : u ∈ markovCayleySphere M m := mem_markovCayleySphere.mpr ⟨hu_len, hu_mc⟩
    have hpos : 0 < (markovCayleySphere M m).card := Finset.card_pos.mpr ⟨u, hu_mem⟩
    omega
  have hzero : Tendsto
      (fun n : ℕ ↦ ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hnm
    simp [hemp n hnm]
  have hγ0 : γ = 0 := tendsto_nhds_unique hratio hzero
  linarith

/-- **Sphere-to-ball ratio on a Markov-Cayley tree** (`banaxialextension.tex` lines 673--687):
if $\gamma = \lim_{n \to \infty} \frac{|\mathcal{T}_{n+1}|}{|\mathcal{T}_n|} > 1$, then
$$\lim_{n \to \infty} \frac{|\mathcal{T}_n|}{|\Delta_n^{\mathcal{T}}|}
  = \frac{\gamma - 1}{\gamma}.$$ -/
theorem tendsto_sphere_div_ball_of_growthRate {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) {γ : ℝ}
    (hγ : 1 < γ)
    (hratio : Tendsto
      (fun n : ℕ ↦ ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ))
      atTop (𝓝 γ)) :
    Tendsto
      (fun n : ℕ ↦ ((markovCayleySphere M n).card : ℝ) / ((markovCayleyBall M n).card : ℝ))
      atTop (𝓝 ((γ - 1) / γ)) := by
  have hpos := card_markovCayleySphere_pos_of_growthRate_gt_one M hγ hratio
  have hlim := tendsto_term_div_partialSum_of_ratio_gt_one hγ
    (fun n ↦ Nat.cast_pos.mpr (hpos n)) hratio
  refine hlim.congr fun n ↦ ?_
  rw [card_markovCayleyBall_eq_sum_sphere M n, Nat.cast_sum]

private theorem card_markovCayleySphere_le_ball {d : ℕ} (M : Matrix (Fin d) (Fin d) ℕ) (n : ℕ) :
    (markovCayleySphere M n).card ≤ (markovCayleyBall M n).card := by
  refine Finset.card_le_card fun w hw ↦ ?_
  rcases mem_markovCayleySphere.mp hw with ⟨hlen, hmc⟩
  exact mem_markovCayleyBall.mpr ⟨le_of_eq hlen, hmc⟩

private theorem eventually_unitChain_ratio_ge {M : Matrix (Fin 2) (Fin 2) ℕ} {γ : ℝ}
    (c : Fin 2) (hγ : 1 < γ)
    (hratio : Tendsto
      (fun n : ℕ ↦ ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ))
      atTop (𝓝 γ)) :
    ∀ᶠ n : ℕ in atTop,
      ((γ - 1) ^ 2 / (2 * γ ^ 2)) ≤
        (((markovCayleyChainRoots M c n).filter fun u ↦
          markovCayleyChainLen M c n u = 1).card : ℝ) / ((markovCayleyBall M n).card : ℝ) := by
  have hpos := card_markovCayleySphere_pos_of_growthRate_gt_one M hγ hratio
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hsb := tendsto_sphere_div_ball_of_growthRate M hγ hratio
  have hinv_r :
      Tendsto (fun n : ℕ ↦ ((markovCayleySphere M n).card : ℝ) /
        ((markovCayleySphere M (n + 1)).card : ℝ)) atTop (𝓝 (1 / γ)) := by
    have h0 := hratio.inv₀ hγ_pos.ne'
    simpa [inv_div, one_div] using h0
  have hshift_prod :
      Tendsto (fun n : ℕ ↦
        (((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ) - 1) *
        (((markovCayleySphere M n).card : ℝ) / ((markovCayleySphere M (n + 1)).card : ℝ)) *
        (((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleyBall M (n + 1)).card : ℝ)))
        atTop (𝓝 ((γ - 1) * (1 / γ) * ((γ - 1) / γ))) :=
    ((hratio.sub tendsto_const_nhds).mul hinv_r).mul (hsb.comp (tendsto_add_atTop_nat 1))
  have hlim_eq : (γ - 1) * (1 / γ) * ((γ - 1) / γ) = (γ - 1) ^ 2 / γ ^ 2 := by ring
  rw [hlim_eq] at hshift_prod
  have hhalf_lt : (γ - 1) ^ 2 / (2 * γ ^ 2) < (γ - 1) ^ 2 / γ ^ 2 := by
    have hnum_pos : 0 < (γ - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hγ)
    have hden_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ_pos
    rw [div_lt_div_iff₀ (by positivity) hden_pos]
    nlinarith
  have hev_shift : ∀ᶠ m : ℕ in atTop,
      (γ - 1) ^ 2 / (2 * γ ^ 2) <
        (((markovCayleySphere M (m + 1)).card : ℝ) / ((markovCayleySphere M m).card : ℝ) - 1) *
        (((markovCayleySphere M m).card : ℝ) / ((markovCayleySphere M (m + 1)).card : ℝ)) *
        (((markovCayleySphere M (m + 1)).card : ℝ) / ((markovCayleyBall M (m + 1)).card : ℝ)) :=
    hshift_prod.eventually (Ioi_mem_nhds hhalf_lt)
  rw [Filter.eventually_atTop] at hev_shift ⊢
  obtain ⟨N, hN⟩ := hev_shift
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hstep := hN (n - 1) (by omega)
  have hsub : n - 1 + 1 = n := by omega
  rw [hsub] at hstep
  have hsp_n_pos : (0 : ℝ) < ((markovCayleySphere M n).card : ℝ) :=
    Nat.cast_pos.mpr (hpos n)
  have hsp_prev_pos : (0 : ℝ) < ((markovCayleySphere M (n - 1)).card : ℝ) :=
    Nat.cast_pos.mpr (hpos (n - 1))
  have hball_pos : (0 : ℝ) < ((markovCayleyBall M n).card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (hpos n) (card_markovCayleySphere_le_ball M n))
  have hbr := sphere_ratio_sub_one_le_twoBranchRatio M (n - 1) (hpos (n - 1))
  rw [hsub] at hbr
  have hprod_le :
      (((markovCayleySphere M n).card : ℝ) / ((markovCayleySphere M (n - 1)).card : ℝ) - 1) *
      (((markovCayleySphere M (n - 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ)) *
      (((markovCayleySphere M n).card : ℝ) / ((markovCayleyBall M n).card : ℝ)) ≤
      (markovCayleyTwoBranchCount M (n - 1) : ℝ) / ((markovCayleyBall M n).card : ℝ) := by
    have hfactor :
        markovCayleyTwoBranchRatio M (n - 1) *
        (((markovCayleySphere M (n - 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ)) *
        (((markovCayleySphere M n).card : ℝ) / ((markovCayleyBall M n).card : ℝ)) =
        (markovCayleyTwoBranchCount M (n - 1) : ℝ) / ((markovCayleyBall M n).card : ℝ) := by
      rw [markovCayleyTwoBranchRatio]
      field_simp [hsp_prev_pos.ne', hsp_n_pos.ne', hball_pos.ne']
    rw [← hfactor]
    have hpos_rhs :
        0 ≤ (((markovCayleySphere M (n - 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ)) :=
      div_nonneg hsp_prev_pos.le hsp_n_pos.le
    have hpos_rhs2 :
        0 ≤ (((markovCayleySphere M n).card : ℝ) / ((markovCayleyBall M n).card : ℝ)) :=
      div_nonneg hsp_n_pos.le hball_pos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbr hpos_rhs) hpos_rhs2
  have hunit :
      (markovCayleyTwoBranchCount M (n - 1) : ℝ) / ((markovCayleyBall M n).card : ℝ) ≤
        (((markovCayleyChainRoots M c n).filter fun u ↦
          markovCayleyChainLen M c n u = 1).card : ℝ) / ((markovCayleyBall M n).card : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (twoBranchCount_le_card_unitChains M c hn1))
      hball_pos.le
  linarith

private theorem markovCayleyEntropyRatio_ge_of_unitChains {A : Type*} [Finite A]
    (M : Matrix (Fin 2) (Fin 2) ℕ) (c : Fin 2)
    (Factors : Fin 2 → Set (ℕ → A)) {X : Set (ℕ → A)}
    (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X)
    (hcard : ∀ n : ℕ, markovCayleyProjCard M Factors n =
      ∏ u ∈ markovCayleyChainRoots M c n, wordComplexity X (markovCayleyChainLen M c n u))
    (n : ℕ) (hball_pos : 0 < (markovCayleyBall M n).card) :
    subshiftEntropy1D X +
      (Real.log (wordComplexity X 1) - subshiftEntropy1D X) *
        ((((markovCayleyChainRoots M c n).filter fun u ↦
          markovCayleyChainLen M c n u = 1).card : ℝ) / ((markovCayleyBall M n).card : ℝ)) ≤
      markovCayleyEntropyRatio M Factors n := by
  rw [markovCayleyEntropyRatio_def, hcard n]
  have hpos_wc : ∀ m : ℕ, (wordComplexity X m : ℝ) ≠ 0 := fun m ↦
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_wordComplexity hX m))
  rw [Nat.cast_prod, Real.log_prod (fun u _ ↦ hpos_wc _)]
  have hball_cast_pos : (0 : ℝ) < ((markovCayleyBall M n).card : ℝ) := Nat.cast_pos.mpr hball_pos
  have hterm_ge : ∀ u ∈ markovCayleyChainRoots M c n,
      (markovCayleyChainLen M c n u : ℝ) * subshiftEntropy1D X +
        (if markovCayleyChainLen M c n u = 1 then
          Real.log (wordComplexity X 1) - subshiftEntropy1D X else 0) ≤
        Real.log (wordComplexity X (markovCayleyChainLen M c n u)) := by
    intro u hu
    split_ifs with h1
    · rw [h1, Nat.cast_one, one_mul]; ring_nf; exact le_refl _
    · rw [add_zero]
      exact mul_subshiftEntropy1D_le_log_wordComplexity hX hinv (markovCayleyChainLen_bounds hu).1
  have hsum_ge := Finset.sum_le_sum hterm_ge
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_markovCayleyChainLen_eq_card_ball M c n, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, nsmul_eq_mul] at hsum_ge
  have hdiv := div_le_div_of_nonneg_right hsum_ge hball_cast_pos.le
  rw [add_div, mul_div_cancel_left₀ _ hball_cast_pos.ne'] at hdiv
  calc
    subshiftEntropy1D X +
        (Real.log (wordComplexity X 1) - subshiftEntropy1D X) *
          ((((markovCayleyChainRoots M c n).filter fun u ↦
            markovCayleyChainLen M c n u = 1).card : ℝ) / ((markovCayleyBall M n).card : ℝ))
      = subshiftEntropy1D X +
        ((((markovCayleyChainRoots M c n).filter fun u ↦
            markovCayleyChainLen M c n u = 1).card : ℝ) *
          (Real.log (wordComplexity X 1) - subshiftEntropy1D X)) /
          ((markovCayleyBall M n).card : ℝ) := by ring
    _ ≤ (∑ u ∈ markovCayleyChainRoots M c n,
          Real.log (wordComplexity X (markovCayleyChainLen M c n u))) /
          ((markovCayleyBall M n).card : ℝ) := hdiv

private theorem markovCayleyEntropyRatio_bddAbove {A : Type*} [Finite A]
    (M : Matrix (Fin 2) (Fin 2) ℕ) (c : Fin 2)
    (Factors : Fin 2 → Set (ℕ → A)) {X : Set (ℕ → A)}
    (hX : X.Nonempty)
    (hcard : ∀ n : ℕ, markovCayleyProjCard M Factors n =
      ∏ u ∈ markovCayleyChainRoots M c n, wordComplexity X (markovCayleyChainLen M c n u)) :
    IsCoboundedUnder (· ≤ ·) atTop (markovCayleyEntropyRatio M Factors) ∧
    IsBoundedUnder (· ≤ ·) atTop (markovCayleyEntropyRatio M Factors) := by
  cases nonempty_fintype A; classical
  have hlow : ∀ n, 0 ≤ markovCayleyEntropyRatio M Factors n := fun n ↦ by
    rw [markovCayleyEntropyRatio_def]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hhi : ∀ n, markovCayleyEntropyRatio M Factors n ≤ Real.log (Fintype.card A) := by
    intro n
    rw [markovCayleyEntropyRatio_def, hcard n]
    have hpos_wc : ∀ m : ℕ, (wordComplexity X m : ℝ) ≠ 0 := fun m ↦
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_wordComplexity hX m))
    rw [Nat.cast_prod, Real.log_prod (fun u _ ↦ hpos_wc _)]
    have hle_sum :
        ∑ u ∈ markovCayleyChainRoots M c n,
          Real.log (wordComplexity X (markovCayleyChainLen M c n u)) ≤
        ∑ u ∈ markovCayleyChainRoots M c n,
          (markovCayleyChainLen M c n u : ℝ) * Real.log (Fintype.card A) := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hwc := wordComplexity_le_card_pow X (markovCayleyChainLen M c n u)
      calc
        Real.log (wordComplexity X (markovCayleyChainLen M c n u))
          ≤ Real.log ((Fintype.card A ^ markovCayleyChainLen M c n u : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr (one_le_wordComplexity hX _)) (Nat.cast_le.mpr hwc)
        _ = (markovCayleyChainLen M c n u : ℝ) * Real.log (Fintype.card A) := by
            rw [Nat.cast_pow, Real.log_pow]
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_markovCayleyChainLen_eq_card_ball M c n] at hle_sum
    by_cases h0 : (markovCayleyBall M n).card = 0
    · rw [h0, Nat.cast_zero, div_zero]
      exact Real.log_natCast_nonneg _
    · have hpos : (0 : ℝ) < ((markovCayleyBall M n).card : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      exact (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hle_sum)
  refine ⟨isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall hlow),
    isBoundedUnder_of ⟨Real.log (Fintype.card A), hhi⟩⟩

/-- **Theorem 4.3(1), $E \times X$ branch** (`banaxialextension.tex`
lines 651, 655--689): if $\mathcal{T}_M \subseteq \mathcal{T}_2$ has sphere growth rate
$\gamma = \lim_{n \to \infty} \frac{|\mathcal{T}_{n+1}|}{|\mathcal{T}_n|} > 1$, and $X \subseteq
A^{\mathbb{N}}$ is a non-empty shift-invariant subshift with
$h(X) < \log |\mathcal{P}(\mathbb{Z}_1, X)|$ (in particular, whenever $X$ is not a full shift on
its active alphabet), then
$$h^{\mathcal{T}_M}(E \times X) > h(X).$$ -/
theorem markovCayleyEntropyLimsup_gt_subshiftEntropy1D_left {A : Type*} [Finite A]
    (M : Matrix (Fin 2) (Fin 2) ℕ) {γ : ℝ} (hγ : 1 < γ)
    (hratio : Tendsto
      (fun n : ℕ ↦ ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ))
      atTop (𝓝 γ))
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X)
    (hstrict : subshiftEntropy1D X < Real.log (wordComplexity X 1)) :
    subshiftEntropy1D X < markovCayleyEntropyLimsup M ![Set.univ, X] := by
  have hpos := card_markovCayleySphere_pos_of_growthRate_gt_one M hγ hratio
  have hev := eventually_unitChain_ratio_ge (M := M) (γ := γ) 1 hγ hratio
  have hcard : ∀ n, markovCayleyProjCard M ![Set.univ, X] n =
      ∏ u ∈ markovCayleyChainRoots M 1 n, wordComplexity X (markovCayleyChainLen M 1 n u) :=
    fun n ↦ markovCayleyProjCard_full_left M hX hinv n
  have hbounds := markovCayleyEntropyRatio_bddAbove M 1 ![Set.univ, X] hX hcard
  have hgap : 0 < Real.log (wordComplexity X 1) - subshiftEntropy1D X := sub_pos.mpr hstrict
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hdelta_pos : 0 < (Real.log (wordComplexity X 1) - subshiftEntropy1D X) *
      ((γ - 1) ^ 2 / (2 * γ ^ 2)) :=
    mul_pos hgap (div_pos (sq_pos_of_pos (sub_pos.mpr hγ)) (by positivity))
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      subshiftEntropy1D X +
        (Real.log (wordComplexity X 1) - subshiftEntropy1D X) * ((γ - 1) ^ 2 / (2 * γ ^ 2)) ≤
      markovCayleyEntropyRatio M ![Set.univ, X] n := by
    filter_upwards [hev] with n hn
    have hball_pos : 0 < (markovCayleyBall M n).card :=
      lt_of_lt_of_le (hpos n) (card_markovCayleySphere_le_ball M n)
    have hge := markovCayleyEntropyRatio_ge_of_unitChains M 1 ![Set.univ, X] hX hinv hcard n
      hball_pos
    have hmul := mul_le_mul_of_nonneg_left hn hgap.le
    linarith
  have hlim_ge :
      subshiftEntropy1D X +
        (Real.log (wordComplexity X 1) - subshiftEntropy1D X) * ((γ - 1) ^ 2 / (2 * γ ^ 2)) ≤
      markovCayleyEntropyLimsup M ![Set.univ, X] := by
    rw [markovCayleyEntropyLimsup_def]
    exact le_limsup_of_frequently_le hev_lb.frequently hbounds.2
  linarith

/-- **Theorem 4.3(1), $X \times E$ branch** (`banaxialextension.tex`
lines 651, 689): under the same hypotheses,
$$h^{\mathcal{T}_M}(X \times E) > h(X).$$ -/
theorem markovCayleyEntropyLimsup_gt_subshiftEntropy1D_right {A : Type*} [Finite A]
    (M : Matrix (Fin 2) (Fin 2) ℕ) {γ : ℝ} (hγ : 1 < γ)
    (hratio : Tendsto
      (fun n : ℕ ↦ ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ))
      atTop (𝓝 γ))
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X)
    (hstrict : subshiftEntropy1D X < Real.log (wordComplexity X 1)) :
    subshiftEntropy1D X < markovCayleyEntropyLimsup M ![X, Set.univ] := by
  have hpos := card_markovCayleySphere_pos_of_growthRate_gt_one M hγ hratio
  have hev := eventually_unitChain_ratio_ge (M := M) (γ := γ) 0 hγ hratio
  have hcard : ∀ n, markovCayleyProjCard M ![X, Set.univ] n =
      ∏ u ∈ markovCayleyChainRoots M 0 n, wordComplexity X (markovCayleyChainLen M 0 n u) :=
    fun n ↦ markovCayleyProjCard_full_right M hX hinv n
  have hbounds := markovCayleyEntropyRatio_bddAbove M 0 ![X, Set.univ] hX hcard
  have hgap : 0 < Real.log (wordComplexity X 1) - subshiftEntropy1D X := sub_pos.mpr hstrict
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hdelta_pos : 0 < (Real.log (wordComplexity X 1) - subshiftEntropy1D X) *
      ((γ - 1) ^ 2 / (2 * γ ^ 2)) :=
    mul_pos hgap (div_pos (sq_pos_of_pos (sub_pos.mpr hγ)) (by positivity))
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      subshiftEntropy1D X +
        (Real.log (wordComplexity X 1) - subshiftEntropy1D X) * ((γ - 1) ^ 2 / (2 * γ ^ 2)) ≤
      markovCayleyEntropyRatio M ![X, Set.univ] n := by
    filter_upwards [hev] with n hn
    have hball_pos : 0 < (markovCayleyBall M n).card :=
      lt_of_lt_of_le (hpos n) (card_markovCayleySphere_le_ball M n)
    have hge := markovCayleyEntropyRatio_ge_of_unitChains M 0 ![X, Set.univ] hX hinv hcard n
      hball_pos
    have hmul := mul_le_mul_of_nonneg_left hn hgap.le
    linarith
  have hlim_ge :
      subshiftEntropy1D X +
        (Real.log (wordComplexity X 1) - subshiftEntropy1D X) * ((γ - 1) ^ 2 / (2 * γ ^ 2)) ≤
      markovCayleyEntropyLimsup M ![X, Set.univ] := by
    rw [markovCayleyEntropyLimsup_def]
    exact le_limsup_of_frequently_le hev_lb.frequently hbounds.2
  linarith

/-- **Theorem 4.3(1) (General trees, $\gamma > 1$)**
(`banaxialextension.tex` lines 650--651): for any Markov-Cayley tree $\mathcal{T}_M \subseteq
\mathcal{T}_2$ with sphere growth rate
$\gamma = \lim_{n \to \infty} \frac{|\mathcal{T}_{n+1}|}{|\mathcal{T}_n|} > 1$,
and any non-empty shift-invariant subshift $X \subseteq A^{\mathbb{N}}$ over a finite alphabet
$A$ that is not a full shift on its active alphabet (i.e., there is a forbidden word over the
active alphabet $\mathcal{P}(\mathbb{Z}_1, X)$), both
$$h^{\mathcal{T}_M}(E \times X) > h(X) \qquad \text{and} \qquad
  h^{\mathcal{T}_M}(X \times E) > h(X).$$ -/
theorem theorem_4_3_part1 {A : Type*} [Finite A]
    (M : Matrix (Fin 2) (Fin 2) ℕ) {γ : ℝ} (hγ : 1 < γ)
    (hratio : Tendsto
      (fun n : ℕ ↦ ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ))
      atTop (𝓝 γ))
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X)
    {L : ℕ} (hL : 1 ≤ L) (w₀ : Fin L → A)
    (hw₀_letters : ∀ j : Fin L, (fun _ : Fin 1 ↦ w₀ j) ∈ prefixBlocks X 1)
    (hw₀_notMem : w₀ ∉ prefixBlocks X L) :
    subshiftEntropy1D X < markovCayleyEntropyLimsup M ![Set.univ, X] ∧
    subshiftEntropy1D X < markovCayleyEntropyLimsup M ![X, Set.univ] := by
  have hstrict := subshiftEntropy1D_lt_log_wordComplexity_one_of_forbidden hX hinv hL w₀
    hw₀_letters hw₀_notMem
  exact ⟨markovCayleyEntropyLimsup_gt_subshiftEntropy1D_left M hγ hratio hX hinv hstrict,
    markovCayleyEntropyLimsup_gt_subshiftEntropy1D_right M hγ hratio hX hinv hstrict⟩

/-! ### 3. Theorem 4.3(2): The polynomial-growth tree $\mathcal{G}_1$ with $\gamma = 1$ -/

private theorem upperTriangularTreeMatrix_apply (a b : Fin 2) :
    upperTriangularTreeMatrix a b = 1 ↔ a = 0 ∨ b = 1 := by
  rw [upperTriangularTreeMatrix_def]
  fin_cases a <;> fin_cases b <;> decide

private theorem isMarkovCayleyList_upperTriangular_iff :
    ∀ l : List (Fin 2),
      IsMarkovCayleyList upperTriangularTreeMatrix l ↔
        ∃ j k : ℕ, l = List.replicate j 0 ++ List.replicate k 1
  | [] => by
    simp only [isMarkovCayleyList_nil, true_iff]
    exact ⟨0, 0, rfl⟩
  | [a] => by
    simp only [isMarkovCayleyList_singleton, true_iff]
    fin_cases a
    · exact ⟨1, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
  | a :: b :: rest => by
    rw [isMarkovCayleyList_cons_cons, upperTriangularTreeMatrix_apply,
      isMarkovCayleyList_upperTriangular_iff (b :: rest)]
    constructor
    · rintro ⟨hab, j, k, hrest⟩
      fin_cases a
      · exact ⟨j + 1, k, by simp [List.replicate_succ, hrest]⟩
      · have hb1 : b = 1 := hab.resolve_left (by decide)
        subst hb1
        rcases j with _ | j'
        · exact ⟨0, k + 1, by simpa [List.replicate_succ] using hrest⟩
        · rw [List.replicate_succ, List.cons_append] at hrest
          injection hrest with h10
          nomatch h10
    · rintro ⟨j, k, heq⟩
      rcases j with _ | j'
      · rcases k with _ | k'
        · simp at heq
        · rw [List.replicate_zero, List.nil_append, List.replicate_succ] at heq
          injection heq with ha1 htail
          subst ha1
          rcases k' with _ | k''
          · simp at htail
          · rw [List.replicate_succ] at htail
            injection htail with hb1 hrest
            subst hb1
            refine ⟨Or.inr rfl, 0, k'' + 1, ?_⟩
            simpa [List.replicate_succ] using hrest
      · rw [List.replicate_succ, List.cons_append] at heq
        injection heq with ha0 htail
        subst ha0
        exact ⟨Or.inl rfl, j', k, htail⟩

/-- **Sphere cardinality of $\mathcal{G}_1$** (`banaxialextension.tex` line 704):
$|\mathcal{T}_n^{\mathcal{G}_1}| = n + 1$ for every $n \in \mathbb{N}$. -/
theorem card_markovCayleySphere_upperTriangular (n : ℕ) :
    (markovCayleySphere upperTriangularTreeMatrix n).card = n + 1 := by
  have heq :
      (markovCayleySphere upperTriangularTreeMatrix n).card = (Finset.range (n + 1)).card := by
    symm
    refine Finset.card_bij
      (fun j _ ↦ FreeMonoid.ofList (List.replicate j 0 ++ List.replicate (n - j) 1)) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [mem_markovCayleySphere, FreeMonoid.toList_ofList, List.length_append,
        List.length_replicate, List.length_replicate, isMarkovCayleyWord_def,
        FreeMonoid.toList_ofList, isMarkovCayleyList_upperTriangular_iff]
      exact ⟨by omega, j, n - j, rfl⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      have hlist : List.replicate j₁ (0 : Fin 2) ++ List.replicate (n - j₁) 1 =
          List.replicate j₂ 0 ++ List.replicate (n - j₂) 1 :=
        congrArg FreeMonoid.toList heq
      have hcnt := congrArg (List.count (0 : Fin 2)) hlist
      have h01 : ((1 : Fin 2) == (0 : Fin 2)) = false := rfl
      simp only [List.count_append, List.count_replicate_self, List.count_replicate, h01,
        Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
      exact hcnt
    · intro w hw
      rw [mem_markovCayleySphere, isMarkovCayleyWord_def,
        isMarkovCayleyList_upperTriangular_iff] at hw
      rcases hw with ⟨hlen, j, k, hwlist⟩
      have hjk : j + k = n := by
        have := congrArg List.length hwlist
        rw [hlen, List.length_append, List.length_replicate, List.length_replicate] at this
        exact this.symm
      refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
      apply FreeMonoid.ext
      rw [FreeMonoid.toList_ofList, hwlist]
      have hk : n - j = k := by omega
      rw [hk]
  rw [heq, Finset.card_range]

/-- **Growth rate $\gamma = 1$ for $\mathcal{G}_1$** (`banaxialextension.tex` lines 652, 690):
$$\lim_{n \to \infty} \frac{|\mathcal{T}_{n+1}^{\mathcal{G}_1}|}{|\mathcal{T}_n^{\mathcal{G}_1}|}
  = 1.$$ -/
theorem tendsto_growthRate_upperTriangular :
    Tendsto
      (fun n : ℕ ↦
        ((markovCayleySphere upperTriangularTreeMatrix (n + 1)).card : ℝ) /
          ((markovCayleySphere upperTriangularTreeMatrix n).card : ℝ))
      atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at h0
  refine h0.congr fun n ↦ ?_
  rw [card_markovCayleySphere_upperTriangular (n + 1), card_markovCayleySphere_upperTriangular n]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast
  field_simp [hne]

/-- **Ball cardinality of $\mathcal{G}_1$** (`banaxialextension.tex` line 704):
$2 |\Delta_n^{\mathcal{G}_1}| = (n + 1)(n + 2)$, i.e.,
$|\Delta_n^{\mathcal{G}_1}| = \frac{(n + 1)(n + 2)}{2}$. -/
theorem two_mul_card_markovCayleyBall_upperTriangular (n : ℕ) :
    2 * (markovCayleyBall upperTriangularTreeMatrix n).card = (n + 1) * (n + 2) := by
  induction n with
  | zero =>
    rw [card_markovCayleyBall_eq_sum_sphere, Finset.sum_range_one,
      card_markovCayleySphere_upperTriangular 0]
  | succ n ih =>
    rw [card_markovCayleyBall_eq_sum_sphere, Finset.sum_range_succ,
      ← card_markovCayleyBall_eq_sum_sphere, mul_add, ih,
      card_markovCayleySphere_upperTriangular (n + 1)]
    ring

/-- **Real-cast ball cardinality of $\mathcal{G}_1$**:
$|\Delta_n^{\mathcal{G}_1}| = \frac{(n + 1)(n + 2)}{2}$. -/
theorem card_markovCayleyBall_upperTriangular_cast (n : ℕ) :
    ((markovCayleyBall upperTriangularTreeMatrix n).card : ℝ) =
      (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) / 2 := by
  have h2 : (2 : ℝ) * ((markovCayleyBall upperTriangularTreeMatrix n).card : ℝ) =
      ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_markovCayleyBall_upperTriangular n
  linarith

private theorem markovCayleyChainRoots_upperTriangular_one (n : ℕ) :
    markovCayleyChainRoots upperTriangularTreeMatrix 1 n =
      (Finset.range (n + 1)).image (fun j ↦ FreeMonoid.ofList (List.replicate j 0)) := by
  ext u
  simp only [mem_markovCayleyChainRoots, mem_markovCayleyBall, isMarkovCayleyWord_def,
    isMarkovCayleyList_upperTriangular_iff, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hlen, j, k, hulist⟩, hlast⟩
    rcases k with _ | k'
    · refine ⟨j, ?_, ?_⟩
      · have := congrArg List.length hulist
        rw [List.replicate_zero, List.append_nil, List.length_replicate] at this
        omega
      · apply FreeMonoid.ext
        simpa [List.replicate_zero] using hulist.symm
    · exfalso
      apply hlast
      rw [hulist, List.getLast?_append_of_ne_nil _ (by simp)]
      have hrep : List.replicate (k' + 1) (1 : Fin 2) = List.replicate k' 1 ++ [1] := by
        rw [← List.replicate_succ']
      rw [hrep, List.getLast?_append_of_ne_nil _ (by simp)]
      rfl
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨by simp; omega, j, 0, by simp⟩, ?_⟩
    rw [FreeMonoid.toList_ofList]
    rcases j with _ | j'
    · simp
    · have hrep : List.replicate (j' + 1) (0 : Fin 2) = List.replicate j' 0 ++ [0] := by
        rw [← List.replicate_succ']
      rw [hrep, List.getLast?_append_of_ne_nil _ (by simp)]
      decide

private theorem markovCayleyChainLen_upperTriangular_one {n j : ℕ} (hj : j ≤ n) :
    markovCayleyChainLen upperTriangularTreeMatrix 1 n
      (FreeMonoid.ofList (List.replicate j 0)) = n + 1 - j := by
  have hiff : ∀ k : ℕ,
      FreeMonoid.ofList (List.replicate j (0 : Fin 2)) * (FreeMonoid.of 1) ^ k ∈
          markovCayleyBall upperTriangularTreeMatrix n ↔
        k < n + 1 - j := by
    intro k
    rw [mem_markovCayleyBall, FreeMonoid.toList_mul, FreeMonoid.toList_ofList, toList_of_pow,
      List.length_append, List.length_replicate, List.length_replicate, isMarkovCayleyWord_def,
      FreeMonoid.toList_mul, FreeMonoid.toList_ofList, toList_of_pow,
      isMarkovCayleyList_upperTriangular_iff]
    exact ⟨fun h ↦ by omega, fun hk ↦ ⟨by omega, j, k, rfl⟩⟩
  have h1 : markovCayleyChainLen upperTriangularTreeMatrix 1 n
      (FreeMonoid.ofList (List.replicate j 0)) ≤ n + 1 - j := by
    by_contra hlt
    rw [not_le] at hlt
    have hmem := (mul_pow_mem_markovCayleyBall_iff upperTriangularTreeMatrix 1 n
      (FreeMonoid.ofList (List.replicate j 0)) (n + 1 - j)).mpr hlt
    exact (lt_irrefl _) ((hiff _).mp hmem)
  have h2 : n + 1 - j ≤ markovCayleyChainLen upperTriangularTreeMatrix 1 n
      (FreeMonoid.ofList (List.replicate j 0)) := by
    have hmem := (hiff (n - j)).mpr (by omega)
    have hlt := (mul_pow_mem_markovCayleyBall_iff upperTriangularTreeMatrix 1 n
      (FreeMonoid.ofList (List.replicate j 0)) (n - j)).mp hmem
    omega
  omega

/-- **Exact block-cardinality formula for $E \times X$ on $\mathcal{G}_1$**
(`banaxialextension.tex` Equation (692), Figure 5): for every $n \in \mathbb{N}$ and every
non-empty shift-invariant $1$-dimensional shift space $X \subseteq A^{\mathbb{N}}$,
$$|\mathcal{P}(\Delta_n^{\mathcal{G}_1}, E \times X)|
  = \prod_{i=1}^{n+1} |\mathcal{P}(\mathbb{Z}_i, X)|.$$ -/
theorem markovCayleyProjCard_upperTriangular_full_left {A : Type*}
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) (n : ℕ) :
    markovCayleyProjCard upperTriangularTreeMatrix ![Set.univ, X] n =
      ∏ i ∈ Finset.Icc 1 (n + 1), wordComplexity X i := by
  rw [markovCayleyProjCard_full_left upperTriangularTreeMatrix hX hinv n,
    markovCayleyChainRoots_upperTriangular_one n]
  have hinj : Set.InjOn (fun j : ℕ ↦ FreeMonoid.ofList (List.replicate j (0 : Fin 2)))
      (Finset.range (n + 1)) := by
    intro j₁ _ j₂ _ heq
    have hlen := congrArg (fun w : FreeMonoid (Fin 2) ↦ w.toList.length) heq
    simpa using hlen
  rw [Finset.prod_image hinj]
  refine Finset.prod_bij (fun j _ ↦ n + 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
  · intro i hi; rw [Finset.mem_Icc] at hi
    exact ⟨n + 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [markovCayleyChainLen_upperTriangular_one (by omega)]

/-- **Weighted Cesàro limit for Theorem 4.3(2)**: if $a_k \to L$, then
$$\lim_{n \to \infty} \frac{\sum_{i=1}^{n+1} i \cdot a_i}{(n + 1)(n + 2) / 2} = L.$$ -/
private theorem tendsto_weighted_cesaro {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) * a i) /
        ((((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) / 2))
      atTop (𝓝 L) := by
  have hsum_id : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) =
        (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) / 2 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at ha
  obtain ⟨M, hM⟩ := ha (ε / 2) (half_pos hε)
  let C : ℝ := ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ) * |a i - L|
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have htail_zero :
      Tendsto (fun n : ℕ ↦ C / ((((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 * C) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (2 * C)).comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n ↦ div_nonneg hC_nonneg (by positivity)) (fun n ↦ ?_)
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hn2 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hden_eq :
        C / ((((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) / 2) =
          (2 * C) / (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by ring
    rw [hden_eq]
    exact div_le_div_of_nonneg_left (by positivity) hn1
      (by nlinarith)
  rw [Metric.tendsto_atTop] at htail_zero
  obtain ⟨N, hN⟩ := htail_zero (ε / 2) (half_pos hε)
  refine ⟨max M N, fun n hn ↦ ?_⟩
  have hnM : M ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  let W : ℝ := (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) / 2
  have hW_pos : 0 < W := by dsimp [W]; positivity
  have hdiff :
      (∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) * a i) / W - L =
        (∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) * (a i - L)) / W := by
    have hL : L = (∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) * L) / W := by
      rw [← Finset.sum_mul, hsum_id n, mul_div_cancel_left₀ L hW_pos.ne']
    conv_lhs => rw [hL]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hW_pos]
  have hsplit :
      Finset.range (n + 1) = Finset.range M ∪ Finset.Ico M (n + 1) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range M) (Finset.Ico M (n + 1)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
  have habs_le :
      |∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) * (a i - L)| ≤
        C + (ε / 2) * W := by
    have hstep1 :
        ∑ i ∈ Finset.Ico M (n + 1), ((i + 1 : ℕ) : ℝ) * |a i - L| ≤
          ∑ i ∈ Finset.Ico M (n + 1), ((i + 1 : ℕ) : ℝ) * (ε / 2) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have hdist := hM i hi.1
      rw [Real.dist_eq] at hdist
      exact mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg _)
    have hstep2 :
        ∑ i ∈ Finset.Ico M (n + 1), ((i + 1 : ℕ) : ℝ) * (ε / 2) ≤
          ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) * (ε / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
        (fun i _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (half_pos hε).le)
    calc
      |∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) * (a i - L)|
        ≤ ∑ i ∈ Finset.range (n + 1), |((i + 1 : ℕ) : ℝ) * (a i - L)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = C + ∑ i ∈ Finset.Ico M (n + 1), ((i + 1 : ℕ) : ℝ) * |a i - L| := by
          rw [hsplit, Finset.sum_union hdisj]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ C + ∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) * (ε / 2) := by linarith
      _ = C + (ε / 2) * W := by
          rw [← Finset.sum_mul, hsum_id n, mul_comm]
  have hC_small : C / W < ε / 2 := by
    have h := hN n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC_nonneg hW_pos.le)] at h
    exact h
  calc
    |∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) * (a i - L)| / W
      ≤ (C + (ε / 2) * W) / W := div_le_div_of_nonneg_right habs_le hW_pos.le
    _ = C / W + ε / 2 := by rw [add_div, mul_div_cancel_right₀ _ hW_pos.ne']
    _ < ε := by linarith

/-- **Entropy coincidence on $\mathcal{G}_1$ for any shift-invariant subshift**
(`banaxialextension.tex` lines 702--710): for every non-empty shift-invariant $1$-dimensional
shift space $X \subseteq A^{\mathbb{N}}$ over a finite alphabet $A$,
$$h^{\mathcal{G}_1}(E \times X) = h(X).$$ -/
theorem hasMarkovCayleyEntropy_upperTriangular_full_left {A : Type*} [Finite A]
    {X : Set (ℕ → A)} (hX : X.Nonempty) (hinv : MapsTo (shift (1 : ℕ)) X X) :
    HasMarkovCayleyEntropy upperTriangularTreeMatrix ![Set.univ, X] (subshiftEntropy1D X) := by
  rw [hasMarkovCayleyEntropy_def]
  have h1d := tendsto_log_wordComplexity_div_subshiftEntropy1D hX hinv
  have hces := tendsto_weighted_cesaro h1d
  refine hces.congr fun n ↦ ?_
  rw [markovCayleyEntropyRatio_def, markovCayleyProjCard_upperTriangular_full_left hX hinv n,
    card_markovCayleyBall_upperTriangular_cast n]
  have hpos_wc : ∀ m : ℕ, (wordComplexity X m : ℝ) ≠ 0 := fun m ↦
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_wordComplexity hX m))
  rw [Nat.cast_prod, Real.log_prod (fun i _ ↦ hpos_wc i)]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
  · intro i₁ _ i₂ _ heq; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    have hi_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    exact mul_div_cancel₀ _ hi_ne

/-- **Theorem 4.3(2) (General trees, $\gamma = 1$)**
(`banaxialextension.tex` lines 650, 652, 690--710): there exists a Markov-Cayley tree
$\mathcal{T} = \mathcal{G}_1 \subseteq \mathcal{T}_2$ (with adjacency matrix
`upperTriangularTreeMatrix`) satisfying
$$\lim_{n \to \infty} \frac{|\mathcal{T}_{n+1}|}{|\mathcal{T}_n|} = 1$$
such that for every finite alphabet `Fin k` ($k \ge 1$) and every primitive $0$-$1$ transition
matrix $A \in \{0, 1\}^{k \times k}$, the Markov shift $X_A$ satisfies
$$h^{\mathcal{T}}(E \times X_A) = h(X_A).$$ -/
theorem theorem_4_3_part2 :
    ∃ M : Matrix (Fin 2) (Fin 2) ℕ,
      M.IsZeroOne ∧
      Tendsto
        (fun n : ℕ ↦
          ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ))
        atTop (𝓝 1) ∧
      ∀ (k : ℕ) (_ : 0 < k) (A : Matrix (Fin k) (Fin k) ℕ),
        A.IsZeroOne → A.IsPrimitiveNat →
          HasMarkovCayleyEntropy M
            ![Set.univ, (oneSidedMarkovShift A : Set (ℕ → Fin k))]
            (subshiftEntropy1D (oneSidedMarkovShift A : Set (ℕ → Fin k))) ∧
          markovCayleyEntropy M
            ![Set.univ, (oneSidedMarkovShift A : Set (ℕ → Fin k))] =
            subshiftEntropy1D (oneSidedMarkovShift A : Set (ℕ → Fin k)) := by
  refine ⟨upperTriangularTreeMatrix, ?_, tendsto_growthRate_upperTriangular, ?_⟩
  · intro i j; rw [upperTriangularTreeMatrix_def]; fin_cases i <;> fin_cases j <;> decide
  · intro k hk A hA01 hAprim
    have hne_fin : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hrow : ∀ a : Fin k, ∃ b : Fin k, A a b = 1 := by
      intro a
      rcases (Matrix.isPrimitiveNat_iff.mp hAprim) with ⟨K, hK, hposK⟩
      have hpos_a := hposK a a
      have hne_walk := (natPow_pos_iff_admissibleWordsBetween_nonempty hA01 K a a).mp hpos_a
      rcases hne_walk with ⟨w, hw, hw0, _⟩
      have hstep := (mem_admissibleWords_iff.mp hw) ⟨0, by omega⟩
      have h0 : (⟨0, by omega⟩ : Fin K).castSucc = 0 := rfl
      rw [h0, hw0] at hstep
      exact ⟨w ⟨1, by omega⟩, hstep⟩
    have hX_ne : (oneSidedMarkovShift A : Set (ℕ → Fin k)).Nonempty := by
      choose f hf using hrow
      refine ⟨fun n ↦ f^[n] ⟨0, hk⟩, ?_⟩
      rw [SetLike.mem_coe, mem_oneSidedMarkovShift_iff]
      intro n
      rw [Function.iterate_succ_apply']
      exact hf _
    have hinv : MapsTo (shift (1 : ℕ))
        (oneSidedMarkovShift A : Set (ℕ → Fin k))
        (oneSidedMarkovShift A : Set (ℕ → Fin k)) := (oneSidedMarkovShift A).mapsTo 1
    have hhas := hasMarkovCayleyEntropy_upperTriangular_full_left hX_ne hinv
    exact ⟨hhas, hhas.markovCayleyEntropy_eq⟩

/-- **Counterexample to the literal proper-subshift reading of Theorem 4.3(1)**
(`banaxialextension.tex` lines 651, 672): taking the full binary tree
$M = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ (sphere growth rate $\gamma = 2 > 1$) and the
singleton subshift $X = \{0^\infty\} \subsetneq (\mathrm{Fin}\ 2)^{\mathbb{N}}$ (which is a proper
subshift of $(\mathrm{Fin}\ 2)^{\mathbb{N}}$ and hence not the full $2$-shift, yet is a full shift
on its $1$-letter active alphabet $\{0\}$), we have
$h^{\mathcal{T}_M}(E \times X) = h^{\mathcal{T}_M}(X \times E) = h(X) = 0$.
Thus the strict inequality in Theorem 4.3(1) requires $X$ not to be a full shift on its active
alphabet $\mathcal{P}(\mathbb{Z}_1, X)$, as stated in `theorem_4_3_part1`. -/
theorem theorem_4_3_part1_subalphabet_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 1]
    let X : Set (ℕ → Fin 2) := {fun _ ↦ (0 : Fin 2)}
    M.IsZeroOne ∧
    Tendsto
      (fun n : ℕ ↦ ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ))
      atTop (𝓝 (2 : ℝ)) ∧
    X.Nonempty ∧
    IsClosed X ∧
    MapsTo (shift (1 : ℕ)) X X ∧
    X ≠ Set.univ ∧
    subshiftEntropy1D X = 0 ∧
    HasMarkovCayleyEntropy M ![Set.univ, X] 0 ∧
    HasMarkovCayleyEntropy M ![X, Set.univ] 0 ∧
    markovCayleyEntropyLimsup M ![Set.univ, X] = subshiftEntropy1D X ∧
    markovCayleyEntropyLimsup M ![X, Set.univ] = subshiftEntropy1D X := by
  intro M X
  have hM01 : M.IsZeroOne := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hall : ∀ l : List (Fin 2), IsMarkovCayleyList M l := by
    intro l
    induction l with
    | nil => exact isMarkovCayleyList_nil M
    | cons a rest ih =>
      cases rest with
      | nil => exact isMarkovCayleyList_singleton M a
      | cons b rest' =>
        rw [isMarkovCayleyList_cons_cons]
        exact ⟨by fin_cases a <;> fin_cases b <;> decide, ih⟩
  have hsp : ∀ n : ℕ, (markovCayleySphere M n).card = 2 ^ n := fun n ↦ by
    have heq : markovCayleySphere M n = treeSphere 2 n := by
      ext g; simp [mem_markovCayleySphere, isMarkovCayleyWord_def, hall]
    rw [heq, card_treeSphere]
  have hgamma : Tendsto
      (fun n : ℕ ↦ ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ))
      atTop (𝓝 (2 : ℝ)) := by
    have hconst : (fun n : ℕ ↦
        ((markovCayleySphere M (n + 1)).card : ℝ) / ((markovCayleySphere M n).card : ℝ)) =
        fun _ ↦ (2 : ℝ) := by
      ext n
      rw [hsp (n + 1), hsp n, pow_succ]
      push_cast
      have hne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      field_simp [hne]
    rw [hconst]
    exact tendsto_const_nhds
  have hX_ne : X.Nonempty := ⟨fun _ ↦ 0, rfl⟩
  have hX_closed : IsClosed X := isClosed_singleton
  have hX_inv : MapsTo (shift (1 : ℕ)) X X := by
    intro x hx; rw [Set.mem_singleton_iff] at hx ⊢; subst hx; rfl
  have hX_prop : X ≠ Set.univ := by
    intro h
    have hmem : (fun _ : ℕ ↦ (1 : Fin 2)) ∈ X := by rw [h]; trivial
    have h0 := congrFun (Set.mem_singleton_iff.mp hmem) 0
    exact absurd h0 (by decide)
  have hwc : ∀ m : ℕ, wordComplexity X m = 1 := fun m ↦ by
    rw [wordComplexity_def]
    have heq : prefixBlocks X m = {fun _ : Fin m ↦ (0 : Fin 2)} := by
      ext w
      simp only [mem_prefixBlocks_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl, rfl⟩; rfl
      · rintro rfl; exact ⟨fun _ ↦ 0, rfl, rfl⟩
    rw [heq]
    simp
  have h1d : subshiftEntropy1D X = 0 := by
    rw [subshiftEntropy1D_def]
    have hfun : (fun n : ℕ ↦ Real.log (wordComplexity X (n + 1)) / ((n + 1 : ℕ) : ℝ)) =
        fun _ ↦ (0 : ℝ) := by
      ext n; simp [hwc]
    rw [hfun]
    exact tendsto_const_nhds.limUnder_eq
  have hleft : HasMarkovCayleyEntropy M ![Set.univ, X] 0 := by
    rw [hasMarkovCayleyEntropy_def]
    have hfun : markovCayleyEntropyRatio M ![Set.univ, X] = fun _ ↦ (0 : ℝ) := by
      ext n
      rw [markovCayleyEntropyRatio_def, markovCayleyProjCard_full_left M hX_ne hX_inv n]
      simp [hwc]
    rw [hfun]
    exact tendsto_const_nhds
  have hright : HasMarkovCayleyEntropy M ![X, Set.univ] 0 := by
    rw [hasMarkovCayleyEntropy_def]
    have hfun : markovCayleyEntropyRatio M ![X, Set.univ] = fun _ ↦ (0 : ℝ) := by
      ext n
      rw [markovCayleyEntropyRatio_def, markovCayleyProjCard_full_right M hX_ne hX_inv n]
      simp [hwc]
    rw [hfun]
    exact tendsto_const_nhds
  exact ⟨hM01, hgamma, hX_ne, hX_closed, hX_inv, hX_prop, h1d, hleft, hright,
    by rw [hleft.markovCayleyEntropyLimsup_eq, h1d],
    by rw [hright.markovCayleyEntropyLimsup_eq, h1d]⟩

end Papers.arxiv_2303_13011
