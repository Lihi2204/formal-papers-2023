module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaouad Mourtada, Tomas Vaškevičius, Nikita
   Zhivotovskiy, "Local Risk Bounds for Statistical Aggregation", arXiv:2306.17151v1,
   https://arxiv.org/abs/2306.17151. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering

import PaperLib.Combinatorics.SetFamily.Trace
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Binary Classifier Classes, Star Number, Mistake-Shell Disagreement, and Integer Thresholds

Combinatorial complexity theory for $\{0, 1\}$-valued function classes
$\mathcal{F} \subseteq (\mathcal{X} \to \mathbb{R})$ formalized in Lean with standard axioms:

1. **Binary function classes, sample projections, VC dimension, and star number**:
   $\{0, 1\}$-valuedness (`IsBinaryClass`), squared-loss / indicator mistake identities, finite
   sample projection $\mathcal{F}|_X \subseteq \{0, 1\}^N$ (`sampleProjection`) with reindexing and
   swap equivariance, binary tuple shattering (`ShattersBinary`), bounded and $\mathbb{N}_\infty$
   Vapnik–Chervonenkis dimension (`HasBinaryVCDimLe`, `binaryVCDim`) bridged to
   `ProbabilityTheory.HasVCDimLe` and Sauer–Shelah growth on `sampleProjection`, and the star
   number (`IsStarWitness`, `HasStarNumberLe`, `starNumber`) with finite-subset equivalence,
   VC-dimension domination $\mathrm{vcDim}(\mathcal{F}) \le \mathfrak{s}(\mathcal{F})$, and
   preservation under `sampleProjection`.
2. **Hanneke–Yang mistake-shell disagreement bound and localized Sauer–Shelah**:
   for any finite subset $\mathcal{H} \subseteq \mathcal{F}|_X$ whose members each make at most $m$
   classification mistakes on $Y \in \{0, 1\}^N$, the coordinate disagreement locus
   `disagreementIndices ℋ` has cardinality at most $(s + 1) m$ whenever $\mathcal{F}$ has star
   number at most $s$, whence $|\mathcal{H}| \le \sum_{j=0}^d \binom{(s + 1) m}{j}$ and
   $|\mathcal{H}| \le (e (s + 1) \max(m, d) / d)^d$ for $d \ge 1$.
3. **Integer thresholds versus pairwise differences**:
   the threshold class $\mathcal{F} = \{x \mapsto \mathbf{1}(x \ge t) : t \in \mathbb{Z}\}$ on
   $\mathbb{Z}$ satisfies `binaryVCDim intThresholds = 1` and `starNumber intThresholds = 2`, while
   its pairwise difference class $\mathcal{F} - \mathcal{F}$ (`diffClass`) contains all integer
   singleton indicators $\mathcal{G} = \{x \mapsto \mathbf{1}(x = t) : t \in \mathbb{Z}\}$ and
   consequently has infinite star number `starNumber (diffClass intThresholds) = ⊤`.

## Main declarations

- `Papers.arxiv_2306_17151.IsBinaryClass`, `Papers.arxiv_2306_17151.sampleProjection`,
  `Papers.arxiv_2306_17151.supportFamily`, `Papers.arxiv_2306_17151.ShattersBinary`,
  `Papers.arxiv_2306_17151.HasBinaryVCDimLe`, `Papers.arxiv_2306_17151.binaryVCDim`.
- `Papers.arxiv_2306_17151.IsStarWitness`, `Papers.arxiv_2306_17151.HasStarNumberLe`,
  `Papers.arxiv_2306_17151.starNumber`,
  `Papers.arxiv_2306_17151.exists_isStarWitness_iff_finset`,
  `Papers.arxiv_2306_17151.binaryVCDim_le_starNumber`.
- `Papers.arxiv_2306_17151.mistakeIndices`, `Papers.arxiv_2306_17151.disagreementIndices`,
  `Papers.arxiv_2306_17151.card_disagreementIndices_le_add_one_mul`,
  `Papers.arxiv_2306_17151.card_mistakeShell_le_sum_choose`,
  `Papers.arxiv_2306_17151.card_mistakeShell_le_pow`.
- `Papers.arxiv_2306_17151.intThresholds`, `Papers.arxiv_2306_17151.intSingletons`,
  `Papers.arxiv_2306_17151.diffClass`, `Papers.arxiv_2306_17151.binaryVCDim_intThresholds`,
  `Papers.arxiv_2306_17151.starNumber_intThresholds`,
  `Papers.arxiv_2306_17151.intSingletons_subset_diffClass_intThresholds`,
  `Papers.arxiv_2306_17151.starNumber_intSingletons`,
  `Papers.arxiv_2306_17151.starNumber_diffClass_intThresholds`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.17151v1`):
- `\label{sec:binaryclass}` (lines 1005–1018, 1051–1052): `IsBinaryClass`, `sampleProjection`,
  `isBinaryClass_sampleProjection`, `ShattersBinary`, `HasBinaryVCDimLe`, `binaryVCDim`,
  `supportFamily`, `IsBinaryClass.hasBinaryVCDimLe_iff_hasVCDimLe_supportFamily`,
  `IsBinaryClass.card_sampleProjection_le_sum_choose`,
  `IsBinaryClass.card_sampleProjection_le_exp_mul_div_pow`, `IsStarWitness`,
  `exists_isStarWitness_iff_finset`, `HasStarNumberLe`, `starNumber`, `binaryVCDim_le_starNumber`,
  `HasBinaryVCDimLe.sampleProjection`, `HasStarNumberLe.sampleProjection`.
- Proof of `\label{thm:transductive-application}` (lines 2895–2927): `intThresholds`,
  `intSingletons`, `diffClass`, `isBinaryClass_intThresholds`, `binaryVCDim_intThresholds`,
  `starNumber_intThresholds`, `intSingletons_subset_diffClass_intThresholds`,
  `starNumber_intSingletons`, `starNumber_diffClass_intThresholds`, `mistakeIndices`,
  `disagreementIndices`, `card_disagreementIndices_le_add_one_mul`,
  `card_disagreementIndices_le_add_one_mul_of_sum_sq_le`, `card_mistakeShell_le_sum_choose`,
  `card_mistakeShell_le_pow`, `card_mistakeShell_le_pow_of_sum_sq_le`.

## Formalization Notes

None for the combinatorial definitions, mistake-shell bounds, or integer threshold example covered
in this module. On line 2926, the polynomial Sauer–Shelah bound $(e (s + 1) m / d)^d$ requires
$1 \le d \le (s + 1) m$ (when $(s + 1) m < d$, in particular at $m = 0$, the binomial sum
$\sum_{j=0}^d \binom{(s + 1) m}{j} = 2^{(s + 1) m} \ge 1$ exceeds $0^d = 0$); both the exact
binomial bound valid for all $m, d \ge 0$ (`card_mistakeShell_le_sum_choose`) and the guarded
polynomial bound using $\max(m, d)$ (`card_mistakeShell_le_pow`, matching line 2932) as well as the
direct $(s + 1) m \ge d$ specialization (`card_mistakeShell_le_pow_of_le`) are formalized below.
-/

@[expose] public section
noncomputable section

open Real Set
open scoped BigOperators

namespace Papers.arxiv_2306_17151

/-! ### 1. Binary Function Classes, Sample Projection, VC Dimension, and Star Number -/

section BinaryClass
variable {𝒳 : Type*}

/-- A function class $\mathcal{F} \subseteq (\mathcal{X} \to \mathbb{R})$ is binary if every member
takes values in $\{0, 1\}$ pointwise. -/
def IsBinaryClass (ℱ : Set (𝒳 → ℝ)) : Prop :=
  ∀ f ∈ ℱ, ∀ x : 𝒳, f x = 0 ∨ f x = 1

/-- Definitional expansion of `IsBinaryClass`. -/
lemma isBinaryClass_def (ℱ : Set (𝒳 → ℝ)) :
    IsBinaryClass ℱ = (∀ f ∈ ℱ, ∀ x : 𝒳, f x = 0 ∨ f x = 1) := rfl

/-- Pointwise $\{0, 1\}$ characterization of `IsBinaryClass`. -/
@[grind =]
theorem isBinaryClass_iff {ℱ : Set (𝒳 → ℝ)} :
    IsBinaryClass ℱ ↔ ∀ f ∈ ℱ, ∀ x : 𝒳, f x = 0 ∨ f x = 1 := Iff.rfl

/-- Subclasses of binary function classes are binary. -/
theorem IsBinaryClass.mono {ℱ 𝒢 : Set (𝒳 → ℝ)} (hsub : ℱ ⊆ 𝒢) (h𝒢 : IsBinaryClass 𝒢) :
    IsBinaryClass ℱ :=
  fun f hf ↦ h𝒢 f (hsub hf)

/-- The empty function class is vacuously binary. -/
@[simp]
theorem isBinaryClass_empty : IsBinaryClass (∅ : Set (𝒳 → ℝ)) :=
  fun _ hf ↦ False.elim (notMem_empty _ hf)

/-- Every function in a binary class takes values in $[0, 1]$. -/
theorem IsBinaryClass.mem_Icc_zero_one {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) {f : 𝒳 → ℝ}
    (hf : f ∈ ℱ) (x : 𝒳) : f x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hℱ f hf x with h | h <;> simp [h]

/-- Uniform envelope $|f(x)| \le 1$ for members of a binary class. -/
theorem IsBinaryClass.abs_le_one {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) {f : 𝒳 → ℝ}
    (hf : f ∈ ℱ) (x : 𝒳) : |f x| ≤ 1 := by
  rcases hℱ f hf x with h | h <;> simp [h]

private lemma sq_sub_eq_abs_of_binary {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a - b) ^ 2 = |a - b| := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private lemma sq_sub_eq_ite_of_binary {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a - b) ^ 2 = if a = b then 0 else 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- For any two functions $f, g$ in a binary class, $(f(x) - g(x))^2 = |f(x) - g(x)|$. -/
theorem IsBinaryClass.sq_sub_eq_abs_sub {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) {f g : 𝒳 → ℝ}
    (hf : f ∈ ℱ) (hg : g ∈ ℱ) (x : 𝒳) : (f x - g x) ^ 2 = |f x - g x| :=
  sq_sub_eq_abs_of_binary (hℱ f hf x) (hℱ g hg x)

/-- For $f$ in a binary class and $y \in \{0, 1\}$, $(f(x) - y)^2$ equals the zero-one mistake
indicator $\mathbf{1}(f(x) \ne y)$. -/
theorem IsBinaryClass.sq_sub_eq_ite {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) {f : 𝒳 → ℝ}
    (hf : f ∈ ℱ) (x : 𝒳) {y : ℝ} (hy : y = 0 ∨ y = 1) :
    (f x - y) ^ 2 = if f x = y then 0 else 1 :=
  sq_sub_eq_ite_of_binary (hℱ f hf x) hy

private def boolVec {N : ℕ} (b : Fin N → Bool) : Fin N → ℝ :=
  fun i ↦ if b i then 1 else 0

private lemma boolVec_injective {N : ℕ} : Function.Injective (@boolVec N) := fun b₁ b₂ h ↦ by
  ext i
  have hi := congrFun h i
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;> simp_all [boolVec]

/-- For a binary function class $\mathcal{F}$, the evaluation image
$\{(f(X_1), \dots, f(X_N)) : f \in \mathcal{F}\}$ on any sample
$X : \mathrm{Fin}\,N \to \mathcal{X}$ is finite. -/
theorem IsBinaryClass.finite_image_eval {N : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (X : Fin N → 𝒳) : ((fun f : 𝒳 → ℝ ↦ fun i : Fin N ↦ f (X i)) '' ℱ).Finite := by
  classical
  refine (Set.finite_range (@boolVec N)).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨fun i ↦ decide (f (X i) = 1), funext fun i ↦ ?_⟩
  rcases hℱ f hf (X i) with h | h <;> simp [boolVec, h]

/-- Finite sample projection $\mathcal{F}|_X = \{(f(X_1), \dots, f(X_N)) : f \in \mathcal{F}\}$
as a `Finset (Fin N → ℝ)` when the evaluation image is finite (in particular whenever
`IsBinaryClass ℱ`), and $\emptyset$ otherwise. -/
def sampleProjection {N : ℕ} (ℱ : Set (𝒳 → ℝ)) (X : Fin N → 𝒳) : Finset (Fin N → ℝ) :=
  let _ := Classical.propDecidable
  if h : ((fun f : 𝒳 → ℝ ↦ fun i : Fin N ↦ f (X i)) '' ℱ).Finite then h.toFinset else ∅

/-- Definitional expansion of `sampleProjection`. -/
lemma sampleProjection_def {N : ℕ} (ℱ : Set (𝒳 → ℝ)) (X : Fin N → 𝒳) :
    sampleProjection ℱ X =
      (let _ := Classical.propDecidable
       if h : ((fun f : 𝒳 → ℝ ↦ fun i : Fin N ↦ f (X i)) '' ℱ).Finite then h.toFinset else ∅) :=
  rfl

/-- Every vector in `sampleProjection ℱ X` arises by evaluating some function $f \in \mathcal{F}$
along $X$. -/
theorem exists_mem_of_mem_sampleProjection {N : ℕ} {ℱ : Set (𝒳 → ℝ)} {X : Fin N → 𝒳}
    {v : Fin N → ℝ} (hv : v ∈ sampleProjection ℱ X) :
    ∃ f ∈ ℱ, ∀ i : Fin N, f (X i) = v i := by
  classical
  rw [sampleProjection_def] at hv
  dsimp only at hv
  split_ifs at hv with hfin
  · obtain ⟨f, hf, rfl⟩ := hfin.mem_toFinset.mp hv
    exact ⟨f, hf, fun _ ↦ rfl⟩
  · exact False.elim (Finset.notMem_empty _ hv)

/-- Membership characterization for `sampleProjection` when the evaluation image is finite. -/
theorem mem_sampleProjection_iff_of_finite {N : ℕ} {ℱ : Set (𝒳 → ℝ)} {X : Fin N → 𝒳}
    (hfin : ((fun f : 𝒳 → ℝ ↦ fun i : Fin N ↦ f (X i)) '' ℱ).Finite) {v : Fin N → ℝ} :
    v ∈ sampleProjection ℱ X ↔ ∃ f ∈ ℱ, (fun i : Fin N ↦ f (X i)) = v := by
  classical
  rw [sampleProjection_def]
  dsimp only
  simp [hfin]

/-- Membership characterization for `sampleProjection` on binary function classes. -/
@[simp, grind =]
theorem mem_sampleProjection_iff {N : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    {X : Fin N → 𝒳} {v : Fin N → ℝ} :
    v ∈ sampleProjection ℱ X ↔ ∃ f ∈ ℱ, (fun i : Fin N ↦ f (X i)) = v :=
  mem_sampleProjection_iff_of_finite (hℱ.finite_image_eval X)

/-- The sample projection of the empty function class is empty. -/
@[simp]
theorem sampleProjection_empty {N : ℕ} (X : Fin N → 𝒳) :
    sampleProjection (∅ : Set (𝒳 → ℝ)) X = ∅ := by
  ext v
  simp

/-- Evaluating any $f \in \mathcal{F}$ along $X$ belongs to `sampleProjection ℱ X` when
`IsBinaryClass ℱ`. -/
theorem eval_mem_sampleProjection {N : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ) {f : 𝒳 → ℝ}
    (hf : f ∈ ℱ) (X : Fin N → 𝒳) : (fun i : Fin N ↦ f (X i)) ∈ sampleProjection ℱ X :=
  (mem_sampleProjection_iff hℱ).mpr ⟨f, hf, rfl⟩

/-- `sampleProjection ℱ X` is nonempty if and only if $\mathcal{F}$ is nonempty (for binary
classes). -/
@[simp]
theorem sampleProjection_nonempty_iff {N : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    {X : Fin N → 𝒳} : (sampleProjection ℱ X).Nonempty ↔ ℱ.Nonempty :=
  ⟨fun ⟨_, hv⟩ ↦ let ⟨f, hf, _⟩ := exists_mem_of_mem_sampleProjection hv; ⟨f, hf⟩,
   fun ⟨_, hf⟩ ↦ ⟨_, eval_mem_sampleProjection hℱ hf X⟩⟩

/-- If `IsBinaryClass ℱ`, then `sampleProjection ℱ X` viewed as a function class on `Fin N` is also
binary. -/
theorem isBinaryClass_sampleProjection {N : ℕ} {ℱ : Set (𝒳 → ℝ)} (hℱ : IsBinaryClass ℱ)
    (X : Fin N → 𝒳) : IsBinaryClass (sampleProjection ℱ X : Set (Fin N → ℝ)) := by
  intro v hv i
  obtain ⟨f, hf, hEq⟩ := exists_mem_of_mem_sampleProjection (Finset.mem_coe.mp hv)
  exact hEq i ▸ hℱ f hf (X i)

/-- Subclass monotonicity of `sampleProjection` when the larger class is binary. -/
theorem sampleProjection_mono {N : ℕ} {ℱ 𝒢 : Set (𝒳 → ℝ)} (hsub : ℱ ⊆ 𝒢) (h𝒢 : IsBinaryClass 𝒢)
    (X : Fin N → 𝒳) : sampleProjection ℱ X ⊆ sampleProjection 𝒢 X := by
  intro v hv
  obtain ⟨f, hf, rfl⟩ := (mem_sampleProjection_iff (h𝒢.mono hsub)).mp hv
  exact (mem_sampleProjection_iff h𝒢).mpr ⟨f, hsub hf, rfl⟩

/-- Exponential cardinality ceiling $|\mathcal{F}|_X| \le 2^N$ for binary function classes. -/
theorem IsBinaryClass.card_sampleProjection_le_two_pow {N : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (X : Fin N → 𝒳) : (sampleProjection ℱ X).card ≤ 2 ^ N := by
  classical
  have hsub : sampleProjection ℱ X ⊆
      (Finset.univ : Finset (Fin N → Bool)).map ⟨boolVec, boolVec_injective⟩ := by
    intro v hv
    obtain ⟨f, hf, rfl⟩ := (mem_sampleProjection_iff hℱ).mp hv
    refine Finset.mem_map.mpr ⟨fun i ↦ decide (f (X i) = 1), Finset.mem_univ _, funext fun i ↦ ?_⟩
    rcases hℱ f hf (X i) with h | h <;> simp [boolVec, h]
  exact (Finset.card_le_card hsub).trans_eq (by simp)

private lemma finite_image_eval_comp_equiv_iff {M N : ℕ} (ℱ : Set (𝒳 → ℝ)) (e : Fin M ≃ Fin N)
    (X : Fin N → 𝒳) :
    ((fun f : 𝒳 → ℝ ↦ fun i : Fin M ↦ f (X (e i))) '' ℱ).Finite ↔
      ((fun f : 𝒳 → ℝ ↦ fun i : Fin N ↦ f (X i)) '' ℱ).Finite := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (h.image fun v : Fin M → ℝ ↦ v ∘ e.symm).subset ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun i ↦ f (X (e i)), ⟨f, hf, rfl⟩, funext fun j ↦ by simp⟩
  · refine (h.image fun v : Fin N → ℝ ↦ v ∘ e).subset ?_
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun i ↦ f (X i), ⟨f, hf, rfl⟩, rfl⟩

/-- Reindexing equivariance of `sampleProjection` along any equivalence $e : \mathrm{Fin}\,M \simeq
\mathrm{Fin}\,N$ (including coordinate permutations and sample-half swaps). -/
theorem sampleProjection_comp_equiv {M N : ℕ} (ℱ : Set (𝒳 → ℝ)) (e : Fin M ≃ Fin N)
    (X : Fin N → 𝒳) :
    sampleProjection ℱ (X ∘ e) =
      (sampleProjection ℱ X).map
        ⟨fun v ↦ v ∘ e, fun u w h ↦ funext fun i ↦ by simpa using congrFun h (e.symm i)⟩ := by
  classical
  ext v
  simp only [Finset.mem_map]
  by_cases hfin : ((fun f : 𝒳 → ℝ ↦ fun i : Fin N ↦ f (X i)) '' ℱ).Finite
  · have hfin' : ((fun f : 𝒳 → ℝ ↦ fun i : Fin M ↦ f ((X ∘ e) i)) '' ℱ).Finite :=
      (finite_image_eval_comp_equiv_iff ℱ e X).mpr hfin
    rw [mem_sampleProjection_iff_of_finite hfin']
    refine ⟨fun ⟨f, hf, hEq⟩ ↦ ⟨fun i ↦ f (X i),
        (mem_sampleProjection_iff_of_finite hfin).mpr ⟨f, hf, rfl⟩, hEq⟩,
      fun ⟨u, hu, hEq⟩ ↦ ?_⟩
    obtain ⟨f, hf, rfl⟩ := (mem_sampleProjection_iff_of_finite hfin).mp hu
    exact ⟨f, hf, hEq⟩
  · have hfin' : ¬ ((fun f : 𝒳 → ℝ ↦ fun i : Fin M ↦ f ((X ∘ e) i)) '' ℱ).Finite :=
      fun h ↦ hfin ((finite_image_eval_comp_equiv_iff ℱ e X).mp h)
    rw [sampleProjection_def, sampleProjection_def]
    dsimp only
    split_ifs
    simp

/-- Membership equivariance of `sampleProjection` under coordinate reindexing. -/
theorem mem_sampleProjection_comp_equiv_iff {M N : ℕ} {ℱ : Set (𝒳 → ℝ)} (e : Fin M ≃ Fin N)
    {X : Fin N → 𝒳} {v : Fin M → ℝ} :
    v ∈ sampleProjection ℱ (X ∘ e) ↔ v ∘ e.symm ∈ sampleProjection ℱ X := by
  rw [sampleProjection_comp_equiv, Finset.mem_map]
  refine ⟨fun ⟨u, hu, hEq⟩ ↦ ?_, fun hv ↦ ⟨v ∘ e.symm, hv, funext fun i ↦ ?_⟩⟩
  · have huEq : u = v ∘ e.symm := funext fun j ↦ by
      have h : u (e (e.symm j)) = v (e.symm j) := congrFun hEq (e.symm j)
      simpa using h
    exact huEq ▸ hu
  · change v (e.symm (e i)) = v i
    simp

/-- Cardinality invariance of `sampleProjection` under coordinate reindexing or permutation. -/
@[simp]
theorem card_sampleProjection_comp_equiv {M N : ℕ} (ℱ : Set (𝒳 → ℝ)) (e : Fin M ≃ Fin N)
    (X : Fin N → 𝒳) :
    (sampleProjection ℱ (X ∘ e)).card = (sampleProjection ℱ X).card := by
  rw [sampleProjection_comp_equiv, Finset.card_map]

end BinaryClass

section VCDimension
variable {𝒳 : Type*}

/-- Binary tuple shattering: $\mathcal{F} \subseteq (\mathcal{X} \to \mathbb{R})$ shatters
$x : \mathrm{Fin}\,d \to \mathcal{X}$ if every $\{0, 1\}$-labeling of $(x_0, \dots, x_{d-1})$ is
realized by some $f \in \mathcal{F}$. -/
def ShattersBinary (ℱ : Set (𝒳 → ℝ)) {d : ℕ} (x : Fin d → 𝒳) : Prop :=
  ∀ b : Fin d → Bool, ∃ f ∈ ℱ, ∀ i : Fin d, f (x i) = if b i then 1 else 0

/-- Definitional expansion of `ShattersBinary`. -/
lemma shattersBinary_def (ℱ : Set (𝒳 → ℝ)) {d : ℕ} (x : Fin d → 𝒳) :
    ShattersBinary ℱ x =
      (∀ b : Fin d → Bool, ∃ f ∈ ℱ, ∀ i : Fin d, f (x i) = if b i then 1 else 0) := rfl

/-- Explicit realization characterization of `ShattersBinary`. -/
@[grind =]
theorem shattersBinary_iff {ℱ : Set (𝒳 → ℝ)} {d : ℕ} {x : Fin d → 𝒳} :
    ShattersBinary ℱ x ↔
      ∀ b : Fin d → Bool, ∃ f ∈ ℱ, ∀ i : Fin d, f (x i) = if b i then 1 else 0 := Iff.rfl

/-- Any shattered tuple $x : \mathrm{Fin}\,d \to \mathcal{X}$ is injective. -/
theorem ShattersBinary.injective {ℱ : Set (𝒳 → ℝ)} {d : ℕ} {x : Fin d → 𝒳}
    (h : ShattersBinary ℱ x) : Function.Injective x := by
  intro i j hxeq
  by_contra hij
  obtain ⟨f, _, hf⟩ := h (fun k ↦ decide (k = i))
  have hi : f (x i) = 1 := by simpa using hf i
  have hj : f (x j) = 0 := by simpa [Ne.symm hij] using hf j
  linarith [hxeq ▸ hi]

/-- Monotonicity of `ShattersBinary` in the function class. -/
theorem ShattersBinary.mono {ℱ 𝒢 : Set (𝒳 → ℝ)} (hsub : ℱ ⊆ 𝒢) {d : ℕ} {x : Fin d → 𝒳}
    (h : ShattersBinary ℱ x) : ShattersBinary 𝒢 x :=
  fun b ↦ let ⟨f, hf, hEq⟩ := h b; ⟨f, hsub hf, hEq⟩

/-- Restricting a shattered tuple along an injection $\iota : \mathrm{Fin}\,k \to \mathrm{Fin}\,d$
preserves `ShattersBinary`. -/
theorem ShattersBinary.comp_injective {ℱ : Set (𝒳 → ℝ)} {k d : ℕ} {x : Fin d → 𝒳}
    (h : ShattersBinary ℱ x) {ι : Fin k → Fin d} (hι : Function.Injective ι) :
    ShattersBinary ℱ (x ∘ ι) := by
  classical
  intro b
  obtain ⟨f, hf, hEq⟩ := h (fun j ↦ if hj : ∃ i : Fin k, ι i = j then b hj.choose else false)
  refine ⟨f, hf, fun i ↦ ?_⟩
  have hex : ∃ i' : Fin k, ι i' = ι i := ⟨i, rfl⟩
  have hchoose : hex.choose = i := hι hex.choose_spec
  have hi := hEq (ι i)
  simp only [Function.comp_apply, hex, ↓reduceDIte, hchoose] at hi ⊢
  exact hi

/-- For a binary function class $\mathcal{F}$, a $d$-tuple $x : \mathrm{Fin}\,d \to \mathcal{X}$ is
shattered if and only if $|\mathcal{F}|_x| = 2^d$. -/
theorem IsBinaryClass.shattersBinary_iff_card_sampleProjection_eq {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) {d : ℕ} (x : Fin d → 𝒳) :
    ShattersBinary ℱ x ↔ (sampleProjection ℱ x).card = 2 ^ d := by
  classical
  let univBool : Finset (Fin d → ℝ) :=
    (Finset.univ : Finset (Fin d → Bool)).map ⟨boolVec, boolVec_injective⟩
  have hsub : sampleProjection ℱ x ⊆ univBool := by
    intro v hv
    obtain ⟨f, hf, rfl⟩ := (mem_sampleProjection_iff hℱ).mp hv
    refine Finset.mem_map.mpr ⟨fun i ↦ decide (f (x i) = 1), Finset.mem_univ _, funext fun i ↦ ?_⟩
    rcases hℱ f hf (x i) with h | h <;> simp [boolVec, h]
  have hcard_univ : univBool.card = 2 ^ d := by simp [univBool]
  refine ⟨fun hshat ↦ ?_, fun hcard b ↦ ?_⟩
  · have heq : sampleProjection ℱ x = univBool := by
      refine Finset.Subset.antisymm hsub fun v hv ↦ ?_
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨f, hf, hEq⟩ := hshat b
      exact (mem_sampleProjection_iff hℱ).mpr ⟨f, hf, funext hEq⟩
    rw [heq, hcard_univ]
  · have heq : sampleProjection ℱ x = univBool :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_univ, hcard])
    have hmem : boolVec b ∈ sampleProjection ℱ x := by
      rw [heq]
      exact Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
    obtain ⟨f, hf, hEq⟩ := (mem_sampleProjection_iff hℱ).mp hmem
    exact ⟨f, hf, fun i ↦ congrFun hEq i⟩

/-- Bounded binary VC dimension: $\mathcal{F}$ shatters no $(d + 1)$-tuple in $\mathcal{X}$. -/
def HasBinaryVCDimLe (ℱ : Set (𝒳 → ℝ)) (d : ℕ) : Prop :=
  ∀ x : Fin (d + 1) → 𝒳, ¬ ShattersBinary ℱ x

/-- Definitional expansion of `HasBinaryVCDimLe`. -/
lemma hasBinaryVCDimLe_def (ℱ : Set (𝒳 → ℝ)) (d : ℕ) :
    HasBinaryVCDimLe ℱ d = (∀ x : Fin (d + 1) → 𝒳, ¬ ShattersBinary ℱ x) := rfl

/-- Explicit characterization of `HasBinaryVCDimLe`. -/
@[grind =]
theorem hasBinaryVCDimLe_iff {ℱ : Set (𝒳 → ℝ)} {d : ℕ} :
    HasBinaryVCDimLe ℱ d ↔ ∀ x : Fin (d + 1) → 𝒳, ¬ ShattersBinary ℱ x := Iff.rfl

/-- `HasBinaryVCDimLe ℱ d` holds iff every shattered $k$-tuple satisfies $k \le d$. -/
theorem hasBinaryVCDimLe_iff_forall_le {ℱ : Set (𝒳 → ℝ)} {d : ℕ} :
    HasBinaryVCDimLe ℱ d ↔ ∀ ⦃k : ℕ⦄ (x : Fin k → 𝒳), ShattersBinary ℱ x → k ≤ d := by
  refine ⟨fun h k x hx ↦ ?_, fun h x hx ↦ by have := h x hx; omega⟩
  by_contra hgt
  push Not at hgt
  exact h (x ∘ Fin.castLE hgt) (hx.comp_injective (Fin.castLE_injective hgt))

/-- Monotonicity of `HasBinaryVCDimLe` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem HasBinaryVCDimLe.mono_left {ℱ 𝒢 : Set (𝒳 → ℝ)} (hsub : ℱ ⊆ 𝒢) {d : ℕ}
    (h : HasBinaryVCDimLe 𝒢 d) : HasBinaryVCDimLe ℱ d :=
  fun x hx ↦ h x (hx.mono hsub)

/-- Monotonicity of `HasBinaryVCDimLe` in the dimension bound $d_1 \le d_2$. -/
theorem HasBinaryVCDimLe.mono_dim {ℱ : Set (𝒳 → ℝ)} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (h : HasBinaryVCDimLe ℱ d₁) : HasBinaryVCDimLe ℱ d₂ :=
  hasBinaryVCDimLe_iff_forall_le.mpr fun _ x hx ↦
    (hasBinaryVCDimLe_iff_forall_le.mp h x hx).trans hd

/-- Vapnik–Chervonenkis dimension of $\mathcal{F} \subseteq (\mathcal{X} \to \mathbb{R})$ in
$\mathbb{N}_\infty$, defined as the supremum of $d \in \mathbb{N}$ over shattered $d$-tuples. -/
def binaryVCDim (ℱ : Set (𝒳 → ℝ)) : ℕ∞ :=
  sSup { q : ℕ∞ | ∃ (d : ℕ) (x : Fin d → 𝒳), ShattersBinary ℱ x ∧ q = (d : ℕ∞) }

/-- Definitional expansion of `binaryVCDim`. -/
lemma binaryVCDim_def (ℱ : Set (𝒳 → ℝ)) :
    binaryVCDim ℱ =
      sSup { q : ℕ∞ | ∃ (d : ℕ) (x : Fin d → 𝒳), ShattersBinary ℱ x ∧ q = (d : ℕ∞) } := rfl

/-- If $\mathcal{F}$ shatters $x : \mathrm{Fin}\,d \to \mathcal{X}$, then
$d \le \mathrm{vcDim}(\mathcal{F})$. -/
theorem ShattersBinary.coe_le_binaryVCDim {ℱ : Set (𝒳 → ℝ)} {d : ℕ} {x : Fin d → 𝒳}
    (h : ShattersBinary ℱ x) : (d : ℕ∞) ≤ binaryVCDim ℱ :=
  le_sSup ⟨d, x, h, rfl⟩

/-- Upper-bound characterization `binaryVCDim ℱ ≤ d ↔ HasBinaryVCDimLe ℱ d`. -/
@[simp]
theorem binaryVCDim_le_coe_iff {ℱ : Set (𝒳 → ℝ)} {d : ℕ} :
    binaryVCDim ℱ ≤ (d : ℕ∞) ↔ HasBinaryVCDimLe ℱ d := by
  rw [binaryVCDim_def, sSup_le_iff, hasBinaryVCDimLe_iff_forall_le]
  refine ⟨fun h k x hx ↦ WithTop.coe_le_coe.mp (h (k : ℕ∞) ⟨k, x, hx, rfl⟩), ?_⟩
  rintro h _ ⟨k, x, hx, rfl⟩
  exact WithTop.coe_le_coe.mpr (h x hx)

/-- Monotonicity of `binaryVCDim` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem binaryVCDim_mono {ℱ 𝒢 : Set (𝒳 → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    binaryVCDim ℱ ≤ binaryVCDim 𝒢 := by
  refine sSup_le_sSup ?_
  rintro _ ⟨d, x, hx, rfl⟩
  exact ⟨d, x, hx.mono hsub, rfl⟩

/-- Support-set family $\{\{x \in \mathcal{X} \mid f(x) = 1\} : f \in \mathcal{F}\} \subseteq
\mathcal{P}(\mathcal{X})$ associated with a function class $\mathcal{F}$. -/
def supportFamily (ℱ : Set (𝒳 → ℝ)) : Set (Set 𝒳) :=
  (fun f : 𝒳 → ℝ ↦ {x : 𝒳 | f x = 1}) '' ℱ

/-- Definitional expansion of `supportFamily`. -/
lemma supportFamily_def (ℱ : Set (𝒳 → ℝ)) :
    supportFamily ℱ = (fun f : 𝒳 → ℝ ↦ {x : 𝒳 | f x = 1}) '' ℱ := rfl

/-- Membership characterization for `supportFamily`. -/
@[simp, grind =]
theorem mem_supportFamily_iff {ℱ : Set (𝒳 → ℝ)} {C : Set 𝒳} :
    C ∈ supportFamily ℱ ↔ ∃ f ∈ ℱ, {x : 𝒳 | f x = 1} = C := Iff.rfl

/-- If `supportFamily ℱ` has set-family VC dimension at most $d$, then `HasBinaryVCDimLe ℱ d`. -/
theorem hasBinaryVCDimLe_of_hasVCDimLe_supportFamily {ℱ : Set (𝒳 → ℝ)} {d : ℕ}
    (hvc : ProbabilityTheory.HasVCDimLe (supportFamily ℱ) d) : HasBinaryVCDimLe ℱ d := by
  intro x hshat
  let S : Finset 𝒳 := Finset.univ.map ⟨x, hshat.injective⟩
  have hcard : S.card = d + 1 := by simp [S]
  refine hvc S hcard fun T hT ↦ ?_
  classical
  obtain ⟨f, hf, hEq⟩ := hshat (fun i ↦ decide (x i ∈ T))
  refine ⟨{z : 𝒳 | f z = 1}, ⟨f, hf, rfl⟩, Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hzS, hfz⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hzS)
    have hi := hEq i
    by_cases hxT : x i ∈ T
    · exact hxT
    · simp [hxT] at hi
      linarith [show f (x i) = 1 from hfz]
  · intro z hzT
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp (hT hzT))
    refine ⟨hT hzT, ?_⟩
    change x i ∈ T at hzT
    change f (x i) = 1
    rw [hEq i]
    simp [hzT]

/-- Exact VC-dimension bridge: for any binary class $\mathcal{F}$, `HasBinaryVCDimLe ℱ d` holds if
and only if `ProbabilityTheory.HasVCDimLe (supportFamily ℱ) d`. -/
theorem IsBinaryClass.hasBinaryVCDimLe_iff_hasVCDimLe_supportFamily {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) {d : ℕ} :
    HasBinaryVCDimLe ℱ d ↔ ProbabilityTheory.HasVCDimLe (supportFamily ℱ) d := by
  refine ⟨fun hbin S hcard hshat ↦ ?_, hasBinaryVCDimLe_of_hasVCDimLe_supportFamily⟩
  let e : Fin (d + 1) ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let x : Fin (d + 1) → 𝒳 := fun i ↦ (e i).1
  have hx_inj : Function.Injective x := fun i j h ↦ e.injective (Subtype.ext h)
  refine hbin x fun b ↦ ?_
  let T : Set 𝒳 := {z : 𝒳 | ∃ i : Fin (d + 1), x i = z ∧ b i = true}
  have hTS : T ⊆ (S : Set 𝒳) := by
    rintro _ ⟨i, rfl, _⟩
    exact (e i).2
  obtain ⟨_, ⟨f, hf, rfl⟩, hSC⟩ := hshat hTS
  refine ⟨f, hf, fun i ↦ ?_⟩
  cases hbi : b i
  · have hnot : x i ∉ T := by
      rintro ⟨j, hjx, hjb⟩
      have hij : j = i := hx_inj hjx
      rw [hij, hbi] at hjb
      exact Bool.false_ne_true hjb
    have hnotC : f (x i) ≠ 1 := fun h1 ↦
      hnot (hSC ▸ ⟨(e i).2, h1⟩)
    rcases hℱ f hf (x i) with h0 | h1
    · simp [h0]
    · exact False.elim (hnotC h1)
  · have hinT : x i ∈ T := ⟨i, rfl, hbi⟩
    have hinC : x i ∈ (S : Set 𝒳) ∩ {z : 𝒳 | f z = 1} := hSC.symm ▸ hinT
    simpa using hinC.2

/-- For a binary function class $\mathcal{F}$, `(sampleProjection ℱ X).card` equals the tuple-trace
cardinality of `supportFamily ℱ` along $X$. -/
theorem IsBinaryClass.card_sampleProjection_eq_card_tupleTrace {N : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (X : Fin N → 𝒳) :
    (sampleProjection ℱ X).card = (ProbabilityTheory.tupleTrace (supportFamily ℱ) X).card := by
  classical
  let vecOfSet : Finset (Fin N) → (Fin N → ℝ) := fun s i ↦ if i ∈ s then 1 else 0
  have hinj : Function.Injective vecOfSet := fun s₁ s₂ h ↦ by
    ext i
    have hi := congrFun h i
    by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp_all [vecOfSet]
  have heq : sampleProjection ℱ X =
      (ProbabilityTheory.tupleTrace (supportFamily ℱ) X).map ⟨vecOfSet, hinj⟩ := by
    ext v
    simp only [mem_sampleProjection_iff hℱ, Finset.mem_map, ProbabilityTheory.mem_tupleTrace_iff,
      mem_supportFamily_iff, Function.Embedding.coeFn_mk]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      refine ⟨Finset.univ.filter fun i : Fin N ↦ f (X i) = 1,
        ⟨{x | f x = 1}, ⟨f, hf, rfl⟩, fun i ↦ by simp⟩, funext fun i ↦ ?_⟩
      rcases hℱ f hf (X i) with h | h <;> simp [vecOfSet, h]
    · rintro ⟨s, ⟨_, ⟨f, hf, rfl⟩, hs⟩, rfl⟩
      refine ⟨f, hf, funext fun i ↦ ?_⟩
      have hsi : i ∈ s ↔ f (X i) = 1 := hs i
      rcases hℱ f hf (X i) with h | h <;> simp [vecOfSet, hsi, h]
  rw [heq, Finset.card_map]

/-- **Sauer–Shelah–Perles bound on `sampleProjection`**: if `IsBinaryClass ℱ` and
`HasBinaryVCDimLe ℱ d`, then $|\mathcal{F}|_X| \le \sum_{k \le d} \binom{N}{k}$. -/
theorem IsBinaryClass.card_sampleProjection_le_sum_choose {N d : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hvc : HasBinaryVCDimLe ℱ d) (X : Fin N → 𝒳) :
    (sampleProjection ℱ X).card ≤ ∑ k ∈ Finset.Iic d, N.choose k := by
  rw [hℱ.card_sampleProjection_eq_card_tupleTrace X, ← Nat.range_succ_eq_Iic]
  have hvc' := (hℱ.hasBinaryVCDimLe_iff_hasVCDimLe_supportFamily).mp hvc
  exact hvc'.card_tupleTrace_fin_le_sum_choose N X

/-- **Polynomial Sauer–Shelah bound on `sampleProjection`**: for $1 \le d \le N$, if
`IsBinaryClass ℱ` and `HasBinaryVCDimLe ℱ d`, then $|\mathcal{F}|_X| \le (e N / d)^d$. -/
theorem IsBinaryClass.card_sampleProjection_le_exp_mul_div_pow {N d : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hvc : HasBinaryVCDimLe ℱ d) (hd : 1 ≤ d) (hdN : d ≤ N)
    (X : Fin N → 𝒳) :
    ((sampleProjection ℱ X).card : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (d : ℝ)) ^ d := by
  have h1 : ((sampleProjection ℱ X).card : ℝ) ≤
      ∑ k ∈ Finset.range (d + 1), (N.choose k : ℝ) := by
    rw [Nat.range_succ_eq_Iic]
    exact_mod_cast hℱ.card_sampleProjection_le_sum_choose hvc X
  exact h1.trans (ProbabilityTheory.sum_choose_le_exp_mul_div_pow hd hdN)

end VCDimension

section StarNumber
variable {𝒳 : Type*}

/-- Star witness of size $s$ for $\mathcal{F} \subseteq (\mathcal{X} \to \mathbb{R})$: an injective
tuple $x : \mathrm{Fin}\,s \to \mathcal{X}$, a center function $f_0 \in \mathcal{F}$, and spoke
functions $f_0', \dots, f_{s-1}' \in \mathcal{F}$ such that $f_0$ and $f_i'$ disagree among
$\{x_0, \dots, x_{s-1}\}$ solely at $x_i$. -/
def IsStarWitness (ℱ : Set (𝒳 → ℝ)) {s : ℕ} (x : Fin s → 𝒳) (f₀ : 𝒳 → ℝ)
    (f : Fin s → 𝒳 → ℝ) : Prop :=
  Function.Injective x ∧ f₀ ∈ ℱ ∧ (∀ i : Fin s, f i ∈ ℱ) ∧
    ∀ i j : Fin s, (f₀ (x j) ≠ f i (x j) ↔ j = i)

/-- Definitional expansion of `IsStarWitness`. -/
lemma isStarWitness_def (ℱ : Set (𝒳 → ℝ)) {s : ℕ} (x : Fin s → 𝒳) (f₀ : 𝒳 → ℝ)
    (f : Fin s → 𝒳 → ℝ) :
    IsStarWitness ℱ x f₀ f =
      (Function.Injective x ∧ f₀ ∈ ℱ ∧ (∀ i : Fin s, f i ∈ ℱ) ∧
        ∀ i j : Fin s, (f₀ (x j) ≠ f i (x j) ↔ j = i)) := rfl

/-- Explicit conjunction characterization of `IsStarWitness`. -/
@[grind =]
theorem isStarWitness_iff {ℱ : Set (𝒳 → ℝ)} {s : ℕ} {x : Fin s → 𝒳} {f₀ : 𝒳 → ℝ}
    {f : Fin s → 𝒳 → ℝ} :
    IsStarWitness ℱ x f₀ f ↔
      Function.Injective x ∧ f₀ ∈ ℱ ∧ (∀ i : Fin s, f i ∈ ℱ) ∧
        ∀ i j : Fin s, (f₀ (x j) ≠ f i (x j) ↔ j = i) := Iff.rfl

/-- Monotonicity of `IsStarWitness` in $\mathcal{F}$. -/
theorem IsStarWitness.mono {ℱ 𝒢 : Set (𝒳 → ℝ)} (hsub : ℱ ⊆ 𝒢) {s : ℕ} {x : Fin s → 𝒳}
    {f₀ : 𝒳 → ℝ} {f : Fin s → 𝒳 → ℝ} (h : IsStarWitness ℱ x f₀ f) :
    IsStarWitness 𝒢 x f₀ f :=
  ⟨h.1, hsub h.2.1, fun i ↦ hsub (h.2.2.1 i), h.2.2.2⟩

/-- Restricting a star witness along an injection $\iota : \mathrm{Fin}\,k \to \mathrm{Fin}\,s$
yields a star witness of size $k$. -/
theorem IsStarWitness.comp_injective {ℱ : Set (𝒳 → ℝ)} {k s : ℕ} {x : Fin s → 𝒳} {f₀ : 𝒳 → ℝ}
    {f : Fin s → 𝒳 → ℝ} (h : IsStarWitness ℱ x f₀ f) {ι : Fin k → Fin s}
    (hι : Function.Injective ι) :
    IsStarWitness ℱ (x ∘ ι) f₀ (f ∘ ι) :=
  ⟨h.1.comp hι, h.2.1, fun i ↦ h.2.2.1 (ι i), fun i j ↦ (h.2.2.2 (ι i) (ι j)).trans hι.eq_iff⟩

/-- Equivalence between the indexed-tuple formulation of a size-$s$ star witness and the finite
subset formulation: there exist $S \subseteq \mathcal{X}$ with $|S| = s$, $f_0 \in \mathcal{F}$,
and for each $z \in S$ some $f_z \in \mathcal{F}$ with $\{w \in S : f_0(w) \ne f_z(w)\} = \{z\}$. -/
theorem exists_isStarWitness_iff_finset {ℱ : Set (𝒳 → ℝ)} {s : ℕ} :
    (∃ (x : Fin s → 𝒳) (f₀ : 𝒳 → ℝ) (f : Fin s → 𝒳 → ℝ), IsStarWitness ℱ x f₀ f) ↔
      ∃ S : Finset 𝒳, S.card = s ∧ ∃ f₀ ∈ ℱ,
        ∀ z ∈ S, ∃ fz ∈ ℱ, {w ∈ (S : Set 𝒳) | f₀ w ≠ fz w} = {z} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, f₀, f, hx, hf₀, hf, hstar⟩
    refine ⟨Finset.univ.map ⟨x, hx⟩, by simp, f₀, hf₀, fun z hz ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    refine ⟨f i, hf i, Set.ext fun w ↦ ?_⟩
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨j, rfl⟩, hne⟩
      rw [(hstar i j).mp hne]
    · rintro rfl
      exact ⟨⟨i, rfl⟩, (hstar i i).mpr rfl⟩
  · rintro ⟨S, hcard, f₀, hf₀, hspokes⟩
    let e : Fin s ≃ S := (Finset.equivFinOfCardEq hcard).symm
    let x : Fin s → 𝒳 := fun i ↦ (e i).1
    have hx : Function.Injective x := fun i j h ↦ e.injective (Subtype.ext h)
    choose f hf_mem hf_eq using fun i : Fin s ↦ hspokes (x i) (e i).2
    refine ⟨x, f₀, f, hx, hf₀, hf_mem, fun i j ↦ ?_⟩
    have hmem : x j ∈ {w ∈ (S : Set 𝒳) | f₀ w ≠ f i w} ↔ x j ∈ ({x i} : Set 𝒳) := by
      rw [hf_eq i]
    simpa [x, (e j).2, hx.eq_iff] using hmem

/-- Every shattered $d$-tuple $x : \mathrm{Fin}\,d \to \mathcal{X}$ supports a star witness of size
$d$ in $\mathcal{F}$. -/
theorem ShattersBinary.exists_isStarWitness {ℱ : Set (𝒳 → ℝ)} {d : ℕ} {x : Fin d → 𝒳}
    (hshat : ShattersBinary ℱ x) :
    ∃ (f₀ : 𝒳 → ℝ) (f : Fin d → 𝒳 → ℝ), IsStarWitness ℱ x f₀ f := by
  obtain ⟨f₀, hf₀, hf₀_eq⟩ := hshat (fun _ ↦ false)
  choose f hf_mem hf_eq using fun i : Fin d ↦ hshat (fun j ↦ decide (j = i))
  refine ⟨f₀, f, hshat.injective, hf₀, hf_mem, fun i j ↦ ?_⟩
  have h0 : f₀ (x j) = 0 := by simpa using hf₀_eq j
  have hi : f i (x j) = if j = i then 1 else 0 := by simpa using hf_eq i j
  rw [h0, hi]
  by_cases hji : j = i <;> simp [hji]

/-- Bounded star number: every star witness in $\mathcal{F}$ has size at most $s$. -/
def HasStarNumberLe (ℱ : Set (𝒳 → ℝ)) (s : ℕ) : Prop :=
  ∀ ⦃k : ℕ⦄ (x : Fin k → 𝒳) (f₀ : 𝒳 → ℝ) (f : Fin k → 𝒳 → ℝ),
    IsStarWitness ℱ x f₀ f → k ≤ s

/-- Definitional expansion of `HasStarNumberLe`. -/
lemma hasStarNumberLe_def (ℱ : Set (𝒳 → ℝ)) (s : ℕ) :
    HasStarNumberLe ℱ s =
      (∀ ⦃k : ℕ⦄ (x : Fin k → 𝒳) (f₀ : 𝒳 → ℝ) (f : Fin k → 𝒳 → ℝ),
        IsStarWitness ℱ x f₀ f → k ≤ s) := rfl

/-- Explicit characterization of `HasStarNumberLe`. -/
@[grind =]
theorem hasStarNumberLe_iff {ℱ : Set (𝒳 → ℝ)} {s : ℕ} :
    HasStarNumberLe ℱ s ↔
      ∀ ⦃k : ℕ⦄ (x : Fin k → 𝒳) (f₀ : 𝒳 → ℝ) (f : Fin k → 𝒳 → ℝ),
        IsStarWitness ℱ x f₀ f → k ≤ s := Iff.rfl

/-- `HasStarNumberLe ℱ s` holds iff $\mathcal{F}$ admits no star witness of size $s + 1$. -/
theorem hasStarNumberLe_iff_not_isStarWitness_succ {ℱ : Set (𝒳 → ℝ)} {s : ℕ} :
    HasStarNumberLe ℱ s ↔
      ∀ (x : Fin (s + 1) → 𝒳) (f₀ : 𝒳 → ℝ) (f : Fin (s + 1) → 𝒳 → ℝ),
        ¬ IsStarWitness ℱ x f₀ f := by
  refine ⟨fun h x f₀ f hstar ↦ by have := h x f₀ f hstar; omega, fun h k x f₀ f hstar ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  exact h (x ∘ Fin.castLE hgt) f₀ (f ∘ Fin.castLE hgt)
    (hstar.comp_injective (Fin.castLE_injective hgt))

/-- Monotonicity of `HasStarNumberLe` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem HasStarNumberLe.mono_left {ℱ 𝒢 : Set (𝒳 → ℝ)} (hsub : ℱ ⊆ 𝒢) {s : ℕ}
    (h : HasStarNumberLe 𝒢 s) : HasStarNumberLe ℱ s :=
  fun _ x f₀ f hstar ↦ h x f₀ f (hstar.mono hsub)

/-- Monotonicity of `HasStarNumberLe` in the upper bound $s_1 \le s_2$. -/
theorem HasStarNumberLe.mono_bound {ℱ : Set (𝒳 → ℝ)} {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    (h : HasStarNumberLe ℱ s₁) : HasStarNumberLe ℱ s₂ :=
  fun _ x f₀ f hstar ↦ (h x f₀ f hstar).trans hs

/-- Star number $\mathfrak{s}(\mathcal{F}) \in \mathbb{N}_\infty$, defined as the supremum of $s$
over all size-$s$ star witnesses in $\mathcal{F}$. -/
def starNumber (ℱ : Set (𝒳 → ℝ)) : ℕ∞ :=
  sSup { q : ℕ∞ | ∃ (s : ℕ) (x : Fin s → 𝒳) (f₀ : 𝒳 → ℝ) (f : Fin s → 𝒳 → ℝ),
    IsStarWitness ℱ x f₀ f ∧ q = (s : ℕ∞) }

/-- Definitional expansion of `starNumber`. -/
lemma starNumber_def (ℱ : Set (𝒳 → ℝ)) :
    starNumber ℱ =
      sSup { q : ℕ∞ | ∃ (s : ℕ) (x : Fin s → 𝒳) (f₀ : 𝒳 → ℝ) (f : Fin s → 𝒳 → ℝ),
        IsStarWitness ℱ x f₀ f ∧ q = (s : ℕ∞) } := rfl

/-- Any size-$s$ star witness gives $(s : \mathbb{N}_\infty) \le \mathrm{starNumber}(\mathcal{F})$.
-/
theorem IsStarWitness.coe_le_starNumber {ℱ : Set (𝒳 → ℝ)} {s : ℕ} {x : Fin s → 𝒳} {f₀ : 𝒳 → ℝ}
    {f : Fin s → 𝒳 → ℝ} (h : IsStarWitness ℱ x f₀ f) : (s : ℕ∞) ≤ starNumber ℱ :=
  le_sSup ⟨s, x, f₀, f, h, rfl⟩

/-- Upper-bound characterization `starNumber ℱ ≤ s ↔ HasStarNumberLe ℱ s`. -/
@[simp]
theorem starNumber_le_coe_iff {ℱ : Set (𝒳 → ℝ)} {s : ℕ} :
    starNumber ℱ ≤ (s : ℕ∞) ↔ HasStarNumberLe ℱ s := by
  rw [starNumber_def, sSup_le_iff, hasStarNumberLe_iff]
  refine ⟨fun h k x f₀ f hstar ↦ WithTop.coe_le_coe.mp (h (k : ℕ∞) ⟨k, x, f₀, f, hstar, rfl⟩), ?_⟩
  rintro h _ ⟨k, x, f₀, f, hstar, rfl⟩
  exact WithTop.coe_le_coe.mpr (h x f₀ f hstar)

/-- Monotonicity of `starNumber` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem starNumber_mono {ℱ 𝒢 : Set (𝒳 → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    starNumber ℱ ≤ starNumber 𝒢 := by
  refine sSup_le_sSup ?_
  rintro _ ⟨s, x, f₀, f, hstar, rfl⟩
  exact ⟨s, x, f₀, f, hstar.mono hsub, rfl⟩

/-- Bounded star number implies bounded binary VC dimension at the same threshold $s$. -/
theorem HasStarNumberLe.hasBinaryVCDimLe {ℱ : Set (𝒳 → ℝ)} {s : ℕ} (hs : HasStarNumberLe ℱ s) :
    HasBinaryVCDimLe ℱ s := by
  intro x hshat
  obtain ⟨f₀, f, hstar⟩ := hshat.exists_isStarWitness
  have := hs x f₀ f hstar
  omega

/-- Binary VC dimension never exceeds the star number:
$\mathrm{vcDim}(\mathcal{F}) \le \mathfrak{s}(\mathcal{F})$. -/
theorem binaryVCDim_le_starNumber (ℱ : Set (𝒳 → ℝ)) : binaryVCDim ℱ ≤ starNumber ℱ := by
  refine sSup_le ?_
  rintro _ ⟨d, x, hshat, rfl⟩
  obtain ⟨f₀, f, hstar⟩ := hshat.exists_isStarWitness
  exact hstar.coe_le_starNumber

private lemma shattersBinary_sampleProjection_imp {N d : ℕ} {ℱ : Set (𝒳 → ℝ)} {X : Fin N → 𝒳}
    {idx : Fin d → Fin N}
    (hshat : ShattersBinary (sampleProjection ℱ X : Set (Fin N → ℝ)) idx) :
    ShattersBinary ℱ (X ∘ idx) := by
  intro b
  obtain ⟨v, hv, hv_eq⟩ := hshat b
  obtain ⟨f, hf, hf_eq⟩ := exists_mem_of_mem_sampleProjection (Finset.mem_coe.mp hv)
  exact ⟨f, hf, fun i ↦ (hf_eq (idx i)).trans (hv_eq i)⟩

private lemma isStarWitness_sampleProjection_imp {N s : ℕ} {ℱ : Set (𝒳 → ℝ)} {X : Fin N → 𝒳}
    {idx : Fin s → Fin N} {v₀ : Fin N → ℝ} {v : Fin s → Fin N → ℝ}
    (hstar : IsStarWitness (sampleProjection ℱ X : Set (Fin N → ℝ)) idx v₀ v) :
    ∃ (f₀ : 𝒳 → ℝ) (f : Fin s → 𝒳 → ℝ), IsStarWitness ℱ (X ∘ idx) f₀ f := by
  obtain ⟨_, hv₀, hv, hiff⟩ := hstar
  obtain ⟨f₀, hf₀, hf₀_eq⟩ := exists_mem_of_mem_sampleProjection (Finset.mem_coe.mp hv₀)
  choose f hf_mem hf_eq using fun i : Fin s ↦
    exists_mem_of_mem_sampleProjection (Finset.mem_coe.mp (hv i))
  have hiff' : ∀ i j : Fin s, f₀ (X (idx j)) ≠ f i (X (idx j)) ↔ j = i := fun i j ↦ by
    rw [hf₀_eq (idx j), hf_eq i (idx j)]
    exact hiff i j
  have hinj : Function.Injective (X ∘ idx) := by
    intro j₁ j₂ hxeq
    have hxeq' : X (idx j₁) = X (idx j₂) := hxeq
    have hj₁ : f₀ (X (idx j₁)) ≠ f j₁ (X (idx j₁)) := (hiff' j₁ j₁).mpr rfl
    have hj₂ : f₀ (X (idx j₂)) ≠ f j₁ (X (idx j₂)) := by rwa [hxeq'] at hj₁
    exact ((hiff' j₁ j₂).mp hj₂).symm
  exact ⟨f₀, f, hinj, hf₀, hf_mem, hiff'⟩

/-- Passing to `sampleProjection ℱ X` preserves `HasBinaryVCDimLe`. -/
theorem HasBinaryVCDimLe.sampleProjection {N d : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hvc : HasBinaryVCDimLe ℱ d) (X : Fin N → 𝒳) :
    HasBinaryVCDimLe (sampleProjection ℱ X : Set (Fin N → ℝ)) d :=
  fun idx hshat ↦ hvc (X ∘ idx) (shattersBinary_sampleProjection_imp hshat)

/-- Passing to `sampleProjection ℱ X` does not increase `binaryVCDim`. -/
theorem binaryVCDim_sampleProjection_le {N : ℕ} (ℱ : Set (𝒳 → ℝ)) (X : Fin N → 𝒳) :
    binaryVCDim (sampleProjection ℱ X : Set (Fin N → ℝ)) ≤ binaryVCDim ℱ := by
  refine sSup_le ?_
  rintro _ ⟨d, idx, hshat, rfl⟩
  exact (shattersBinary_sampleProjection_imp hshat).coe_le_binaryVCDim

/-- Passing to `sampleProjection ℱ X` preserves `HasStarNumberLe`. -/
theorem HasStarNumberLe.sampleProjection {N s : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hs : HasStarNumberLe ℱ s) (X : Fin N → 𝒳) :
    HasStarNumberLe (sampleProjection ℱ X : Set (Fin N → ℝ)) s := by
  intro k idx v₀ v hstar
  obtain ⟨f₀, f, hstar'⟩ := isStarWitness_sampleProjection_imp hstar
  exact hs (X ∘ idx) f₀ f hstar'

/-- Passing to `sampleProjection ℱ X` does not increase `starNumber`. -/
theorem starNumber_sampleProjection_le {N : ℕ} (ℱ : Set (𝒳 → ℝ)) (X : Fin N → 𝒳) :
    starNumber (sampleProjection ℱ X : Set (Fin N → ℝ)) ≤ starNumber ℱ := by
  refine sSup_le ?_
  rintro _ ⟨s, idx, v₀, v, hstar, rfl⟩
  obtain ⟨f₀, f, hstar'⟩ := isStarWitness_sampleProjection_imp hstar
  exact hstar'.coe_le_starNumber

end StarNumber

/-! ### 2. Hanneke–Yang Mistake-Shell Disagreement Bound and Localized Sauer–Shelah -/

section MistakeShell
variable {𝒳 : Type*}

/-- Mistake index set $\{i \in \mathrm{Fin}\,N \mid v_i \ne Y_i\}$ of a prediction vector $v$
against target labels $Y$. -/
def mistakeIndices {N : ℕ} (v Y : Fin N → ℝ) : Finset (Fin N) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun i : Fin N ↦ v i ≠ Y i

/-- Definitional expansion of `mistakeIndices`. -/
lemma mistakeIndices_def {N : ℕ} (v Y : Fin N → ℝ) :
    mistakeIndices v Y =
      (let _ := Classical.propDecidable
       Finset.univ.filter fun i : Fin N ↦ v i ≠ Y i) := rfl

/-- Membership characterization for `mistakeIndices`. -/
@[simp, grind =]
theorem mem_mistakeIndices_iff {N : ℕ} {v Y : Fin N → ℝ} {i : Fin N} :
    i ∈ mistakeIndices v Y ↔ v i ≠ Y i := by
  classical
  rw [mistakeIndices_def]
  simp

/-- Compatibility with explicit `Finset.univ.filter` under any `DecidablePred` instance. -/
theorem mistakeIndices_eq_filter {N : ℕ} (v Y : Fin N → ℝ)
    [DecidablePred fun i : Fin N ↦ v i ≠ Y i] :
    mistakeIndices v Y = Finset.univ.filter fun i : Fin N ↦ v i ≠ Y i := by
  ext i
  simp

/-- For $\{0, 1\}$-valued vectors $v, Y : \mathrm{Fin}\,N \to \mathbb{R}$, the sum of squared
errors equals the cardinality of `mistakeIndices v Y`. -/
theorem sum_sq_sub_eq_card_mistakeIndices {N : ℕ} {v Y : Fin N → ℝ}
    (hv : ∀ i : Fin N, v i = 0 ∨ v i = 1) (hY : ∀ i : Fin N, Y i = 0 ∨ Y i = 1) :
    (∑ i : Fin N, (v i - Y i) ^ 2) = ((mistakeIndices v Y).card : ℝ) := by
  classical
  have hterm : ∀ i : Fin N, (v i - Y i) ^ 2 = if i ∈ mistakeIndices v Y then (1 : ℝ) else 0 := by
    intro i
    rw [sq_sub_eq_ite_of_binary (hv i) (hY i)]
    by_cases h : v i = Y i
    · have hnot : i ∉ mistakeIndices v Y := by simp [h]
      simp [h, hnot]
    · have hin : i ∈ mistakeIndices v Y := by simp [h]
      simp [h, hin]
  calc (∑ i : Fin N, (v i - Y i) ^ 2)
      = ∑ i : Fin N, if i ∈ mistakeIndices v Y then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ((mistakeIndices v Y).card : ℝ) := by
        simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Equivalence between mistake-count bounds and sum-of-squares bounds on $\{0, 1\}^N$. -/
theorem card_mistakeIndices_le_iff_sum_sq_sub_le {N m : ℕ} {v Y : Fin N → ℝ}
    (hv : ∀ i : Fin N, v i = 0 ∨ v i = 1) (hY : ∀ i : Fin N, Y i = 0 ∨ Y i = 1) :
    (mistakeIndices v Y).card ≤ m ↔ (∑ i : Fin N, (v i - Y i) ^ 2) ≤ (m : ℝ) := by
  rw [sum_sq_sub_eq_card_mistakeIndices hv hY]
  exact_mod_cast Iff.rfl

/-- Disagreement coordinate set $\{i \in \mathrm{Fin}\,N \mid \exists u, w \in \mathcal{H},\,
u_i \ne w_i\}$ of a finite family $\mathcal{H}$ of sample prediction vectors. -/
def disagreementIndices {N : ℕ} (ℋ : Finset (Fin N → ℝ)) : Finset (Fin N) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun i : Fin N ↦ ∃ u ∈ ℋ, ∃ w ∈ ℋ, u i ≠ w i

/-- Definitional expansion of `disagreementIndices`. -/
lemma disagreementIndices_def {N : ℕ} (ℋ : Finset (Fin N → ℝ)) :
    disagreementIndices ℋ =
      (let _ := Classical.propDecidable
       Finset.univ.filter fun i : Fin N ↦ ∃ u ∈ ℋ, ∃ w ∈ ℋ, u i ≠ w i) := rfl

/-- Membership characterization for `disagreementIndices`. -/
@[simp, grind =]
theorem mem_disagreementIndices_iff {N : ℕ} {ℋ : Finset (Fin N → ℝ)} {i : Fin N} :
    i ∈ disagreementIndices ℋ ↔ ∃ u ∈ ℋ, ∃ w ∈ ℋ, u i ≠ w i := by
  classical
  rw [disagreementIndices_def]
  simp

/-- The disagreement index set of an empty family is empty. -/
@[simp]
theorem disagreementIndices_empty {N : ℕ} :
    disagreementIndices (∅ : Finset (Fin N → ℝ)) = ∅ := by
  ext i
  simp

/-- The disagreement index set of a singleton family is empty. -/
@[simp]
theorem disagreementIndices_singleton {N : ℕ} (v : Fin N → ℝ) :
    disagreementIndices ({v} : Finset (Fin N → ℝ)) = ∅ := by
  ext i
  simp

/-- Monotonicity of `disagreementIndices` under $\mathcal{H}_1 \subseteq \mathcal{H}_2$. -/
theorem disagreementIndices_mono {N : ℕ} {ℋ₁ ℋ₂ : Finset (Fin N → ℝ)} (hsub : ℋ₁ ⊆ ℋ₂) :
    disagreementIndices ℋ₁ ⊆ disagreementIndices ℋ₂ := by
  intro i hi
  obtain ⟨u, hu, w, hw, hne⟩ := mem_disagreementIndices_iff.mp hi
  exact mem_disagreementIndices_iff.mpr ⟨u, hsub hu, w, hsub hw, hne⟩

/-- All vectors in $\mathcal{H}$ agree at every index outside `disagreementIndices ℋ`. -/
theorem eq_of_notMem_disagreementIndices {N : ℕ} {ℋ : Finset (Fin N → ℝ)} {u w : Fin N → ℝ}
    (hu : u ∈ ℋ) (hw : w ∈ ℋ) {i : Fin N} (hi : i ∉ disagreementIndices ℋ) : u i = w i := by
  by_contra hne
  exact hi (mem_disagreementIndices_iff.mpr ⟨u, hu, w, hw, hne⟩)

/-- **Hanneke–Yang mistake-shell disagreement bound**: if $\mathcal{F}$ has star number at most
$s$, $\mathcal{H} \subseteq \mathcal{F}|_X$, and every $v \in \mathcal{H}$ makes at most $m$
mistakes against $Y$, then $|\mathrm{disagreementIndices}(\mathcal{H})| \le (s + 1) m$. -/
theorem card_disagreementIndices_le_add_one_mul {N s m : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hs : HasStarNumberLe ℱ s) {X : Fin N → 𝒳} {Y : Fin N → ℝ} {ℋ : Finset (Fin N → ℝ)}
    (hℋ : ℋ ⊆ sampleProjection ℱ X) (hm : ∀ v ∈ ℋ, (mistakeIndices v Y).card ≤ m) :
    (disagreementIndices ℋ).card ≤ (s + 1) * m := by
  classical
  rcases ℋ.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  let M : (Fin N → ℝ) → Finset (Fin N) := fun v ↦ mistakeIndices v Y
  let U : Finset (Fin N) := ℋ.biUnion fun v ↦ M v \ M v₀
  have hdis_sub : disagreementIndices ℋ ⊆ M v₀ ∪ U := by
    intro i hi
    obtain ⟨u, hu, w, hw, hne⟩ := mem_disagreementIndices_iff.mp hi
    by_contra hnot
    have hnot₀ : i ∉ M v₀ := fun h0 ↦ hnot (Finset.mem_union_left _ h0)
    have hnotU : i ∉ U := fun hU ↦ hnot (Finset.mem_union_right _ hU)
    have huY : u i = Y i := by
      by_contra huY
      exact hnotU (Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_sdiff.mpr ⟨mem_mistakeIndices_iff.mpr huY, hnot₀⟩⟩)
    have hwY : w i = Y i := by
      by_contra hwY
      exact hnotU (Finset.mem_biUnion.mpr ⟨w, hw,
        Finset.mem_sdiff.mpr ⟨mem_mistakeIndices_iff.mpr hwY, hnot₀⟩⟩)
    exact hne (huY.trans hwY.symm)
  let covers : Finset (Finset (Fin N → ℝ)) :=
    ℋ.powerset.filter fun 𝒢 ↦ (𝒢.biUnion fun v ↦ M v \ M v₀) = U
  have hcovers_ne : covers.Nonempty :=
    ⟨ℋ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, rfl⟩⟩
  obtain ⟨𝒢, h𝒢_mem, h𝒢_min⟩ := Finset.exists_min_image covers Finset.card hcovers_ne
  have h𝒢_sub : 𝒢 ⊆ ℋ := Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒢_mem).1
  have h𝒢_cov : (𝒢.biUnion fun v ↦ M v \ M v₀) = U := (Finset.mem_filter.mp h𝒢_mem).2
  have hpriv : ∀ v ∈ 𝒢, ((M v \ M v₀) \ (𝒢.erase v).biUnion fun w ↦ M w \ M v₀).Nonempty := by
    intro v hv
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub_er : M v \ M v₀ ⊆ (𝒢.erase v).biUnion fun w ↦ M w \ M v₀ :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hcov_er : ((𝒢.erase v).biUnion fun w ↦ M w \ M v₀) = U := by
      refine Finset.Subset.antisymm ?_ ?_
      · rw [← h𝒢_cov]
        exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset v 𝒢)
      · calc U = 𝒢.biUnion fun w ↦ M w \ M v₀ := h𝒢_cov.symm
          _ = (insert v (𝒢.erase v)).biUnion fun w ↦ M w \ M v₀ := by
            rw [Finset.insert_erase hv]
          _ = (M v \ M v₀) ∪ ((𝒢.erase v).biUnion fun w ↦ M w \ M v₀) :=
            Finset.biUnion_insert
          _ ⊆ (𝒢.erase v).biUnion fun w ↦ M w \ M v₀ :=
            Finset.union_subset hsub_er Finset.Subset.rfl
    have her_mem : 𝒢.erase v ∈ covers :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset v 𝒢).trans h𝒢_sub),
        hcov_er⟩
    have hle := h𝒢_min (𝒢.erase v) her_mem
    have hlt : (𝒢.erase v).card < 𝒢.card := Finset.card_erase_lt_of_mem hv
    omega
  have h𝒢_le_s : 𝒢.card ≤ s := by
    let k : ℕ := 𝒢.card
    let e : Fin k ≃ 𝒢 := (Finset.equivFin 𝒢).symm
    choose idx hidx using fun a : Fin k ↦ hpriv (e a).1 (e a).2
    have hv₀_proj : v₀ ∈ sampleProjection ℱ X := hℋ hv₀
    obtain ⟨f₀, hf₀, hf₀_eq⟩ := exists_mem_of_mem_sampleProjection hv₀_proj
    choose f hf_mem hf_eq using fun a : Fin k ↦
      exists_mem_of_mem_sampleProjection (hℋ (h𝒢_sub (e a).2))
    have hiff : ∀ a b : Fin k, f₀ (X (idx b)) ≠ f a (X (idx b)) ↔ b = a := by
      intro a b
      rw [hf₀_eq (idx b), hf_eq a (idx b)]
      have hb := hidx b
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase, not_exists,
        not_and] at hb
      obtain ⟨⟨hb_in, hb_not₀⟩, hb_priv⟩ := hb
      have hv₀_eq : v₀ (idx b) = Y (idx b) := by
        by_contra hne
        exact hb_not₀ (mem_mistakeIndices_iff.mpr hne)
      by_cases hba : b = a
      · subst hba
        have hva_ne : (e b).1 (idx b) ≠ Y (idx b) := mem_mistakeIndices_iff.mp hb_in
        exact ⟨fun _ ↦ rfl, fun _ heq ↦ hva_ne (heq.symm.trans hv₀_eq)⟩
      · have hval_ne : (e a).1 ≠ (e b).1 := fun hval ↦
          hba (e.injective (Subtype.ext hval)).symm
        have hva_not : idx b ∉ M (e a).1 := fun hin ↦
          hb_priv (e a).1 ⟨hval_ne, (e a).2⟩ hin hb_not₀
        have hva_eq : (e a).1 (idx b) = Y (idx b) := by
          by_contra hne
          exact hva_not (mem_mistakeIndices_iff.mpr hne)
        simp [hba, hv₀_eq, hva_eq]
    have hinj : Function.Injective (fun b : Fin k ↦ X (idx b)) := by
      intro b₁ b₂ hxeq
      have hxeq' : X (idx b₁) = X (idx b₂) := hxeq
      have hb₁ : f₀ (X (idx b₁)) ≠ f b₁ (X (idx b₁)) := (hiff b₁ b₁).mpr rfl
      have hb₂ : f₀ (X (idx b₂)) ≠ f b₁ (X (idx b₂)) := by rwa [hxeq'] at hb₁
      exact ((hiff b₁ b₂).mp hb₂).symm
    exact hs (fun b ↦ X (idx b)) f₀ f ⟨hinj, hf₀, hf_mem, hiff⟩
  have hU_card : U.card ≤ s * m := by
    rw [← h𝒢_cov]
    calc (𝒢.biUnion fun v ↦ M v \ M v₀).card
        ≤ ∑ v ∈ 𝒢, (M v \ M v₀).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ 𝒢, (M v).card := Finset.sum_le_sum fun v _ ↦ Finset.card_le_card Finset.sdiff_subset
      _ ≤ ∑ _v ∈ 𝒢, m := Finset.sum_le_sum fun v hv ↦ hm v (h𝒢_sub hv)
      _ = 𝒢.card * m := by simp
      _ ≤ s * m := Nat.mul_le_mul_right m h𝒢_le_s
  calc (disagreementIndices ℋ).card
      ≤ (M v₀ ∪ U).card := Finset.card_le_card hdis_sub
    _ ≤ (M v₀).card + U.card := Finset.card_union_le _ _
    _ ≤ m + s * m := Nat.add_le_add (hm v₀ hv₀) hU_card
    _ = (s + 1) * m := by ring

/-- Squared-loss formulation of `card_disagreementIndices_le_add_one_mul` on $\{0, 1\}$-valued
classes and $\{0, 1\}$ labels $Y$. -/
theorem card_disagreementIndices_le_add_one_mul_of_sum_sq_le {N s m : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hs : HasStarNumberLe ℱ s) {X : Fin N → 𝒳} {Y : Fin N → ℝ}
    (hY : ∀ i : Fin N, Y i = 0 ∨ Y i = 1) {ℋ : Finset (Fin N → ℝ)}
    (hℋ : ℋ ⊆ sampleProjection ℱ X)
    (hm : ∀ v ∈ ℋ, (∑ i : Fin N, (v i - Y i) ^ 2) ≤ (m : ℝ)) :
    (disagreementIndices ℋ).card ≤ (s + 1) * m := by
  refine card_disagreementIndices_le_add_one_mul (Y := Y) hs hℋ fun v hv ↦ ?_
  have hv_bin : ∀ i : Fin N, v i = 0 ∨ v i = 1 :=
    (isBinaryClass_sampleProjection hℱ X) v (Finset.mem_coe.mpr (hℋ hv))
  exact (card_mistakeIndices_le_iff_sum_sq_sub_le hv_bin hY).mpr (hm v hv)

/-- Restricting $\mathcal{H} \subseteq \mathcal{F}|_X$ to `disagreementIndices ℋ` bounds
$|\mathcal{H}|$ by the Sauer–Shelah binomial sum over $|\mathrm{disagreementIndices}(\mathcal{H})|$.
-/
theorem card_le_sum_choose_card_disagreementIndices {N d : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hvc : HasBinaryVCDimLe ℱ d) {X : Fin N → 𝒳}
    {ℋ : Finset (Fin N → ℝ)} (hℋ : ℋ ⊆ sampleProjection ℱ X) :
    ℋ.card ≤ ∑ j ∈ Finset.Iic d, (disagreementIndices ℋ).card.choose j := by
  classical
  let D : Finset (Fin N) := disagreementIndices ℋ
  let e : Fin D.card ≃ D := (Finset.equivFin D).symm
  let res : (Fin N → ℝ) → (Fin D.card → ℝ) := fun v j ↦ v (e j).1
  have hinj : Set.InjOn res (ℋ : Set (Fin N → ℝ)) := by
    intro u hu w hw heq
    ext i
    by_cases hi : i ∈ D
    · let j : Fin D.card := e.symm ⟨i, hi⟩
      have hij : (e j).1 = i := by simp [j]
      simpa [res, hij] using congrFun heq j
    · exact eq_of_notMem_disagreementIndices (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hw) hi
  have hsub : ℋ.image res ⊆ sampleProjection ℱ (fun j : Fin D.card ↦ X (e j).1) := by
    intro u' hu'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨f, hf, hf_eq⟩ := exists_mem_of_mem_sampleProjection (hℋ hu)
    exact (mem_sampleProjection_iff hℱ).mpr ⟨f, hf, funext fun j ↦ hf_eq (e j).1⟩
  calc ℋ.card
      = (ℋ.image res).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (sampleProjection ℱ (fun j : Fin D.card ↦ X (e j).1)).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.Iic d, D.card.choose j :=
        hℱ.card_sampleProjection_le_sum_choose hvc (fun j : Fin D.card ↦ X (e j).1)

/-- **Localized Sauer–Shelah mistake-shell bound (exact binomial form)**: if `IsBinaryClass ℱ`,
`HasBinaryVCDimLe ℱ d`, `HasStarNumberLe ℱ s`, $\mathcal{H} \subseteq \mathcal{F}|_X$, and every
$v \in \mathcal{H}$ makes at most $m$ mistakes on $Y$, then
$|\mathcal{H}| \le \sum_{j \le d} \binom{(s + 1) m}{j}$. -/
theorem card_mistakeShell_le_sum_choose {N d s m : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hvc : HasBinaryVCDimLe ℱ d) (hs : HasStarNumberLe ℱ s)
    {X : Fin N → 𝒳} {Y : Fin N → ℝ} {ℋ : Finset (Fin N → ℝ)}
    (hℋ : ℋ ⊆ sampleProjection ℱ X) (hm : ∀ v ∈ ℋ, (mistakeIndices v Y).card ≤ m) :
    ℋ.card ≤ ∑ j ∈ Finset.Iic d, ((s + 1) * m).choose j := by
  have hdis := card_disagreementIndices_le_add_one_mul hs hℋ hm
  exact (card_le_sum_choose_card_disagreementIndices hℱ hvc hℋ).trans
    (Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose j hdis)

/-- **Localized Sauer–Shelah mistake-shell bound (polynomial form)**: for $d \ge 1$, every
$m$-mistake shell $\mathcal{H} \subseteq \mathcal{F}|_X$ satisfies
$|\mathcal{H}| \le (e (s + 1) \max(m, d) / d)^d$. -/
theorem card_mistakeShell_le_pow {N d s m : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hvc : HasBinaryVCDimLe ℱ d) (hs : HasStarNumberLe ℱ s)
    (hd : 1 ≤ d) {X : Fin N → 𝒳} {Y : Fin N → ℝ} {ℋ : Finset (Fin N → ℝ)}
    (hℋ : ℋ ⊆ sampleProjection ℱ X) (hm : ∀ v ∈ ℋ, (mistakeIndices v Y).card ≤ m) :
    (ℋ.card : ℝ) ≤ (Real.exp 1 * (s + 1 : ℝ) * (max m d : ℝ) / (d : ℝ)) ^ d := by
  let M : ℕ := (s + 1) * max m d
  have hmM : (s + 1) * m ≤ M := Nat.mul_le_mul_left (s + 1) (le_max_left m d)
  have hdM : d ≤ M := by
    calc d = 1 * d := (Nat.one_mul d).symm
      _ ≤ (s + 1) * max m d := Nat.mul_le_mul (Nat.succ_pos s) (le_max_right m d)
  have hsum : ℋ.card ≤ ∑ j ∈ Finset.range (d + 1), M.choose j := by
    rw [Nat.range_succ_eq_Iic]
    exact (card_mistakeShell_le_sum_choose hℱ hvc hs hℋ hm).trans
      (Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose j hmM)
  have hcast : (ℋ.card : ℝ) ≤ ∑ j ∈ Finset.range (d + 1), (M.choose j : ℝ) := by
    exact_mod_cast hsum
  refine (hcast.trans (ProbabilityTheory.sum_choose_le_exp_mul_div_pow hd hdM)).trans_eq ?_
  have hM : (M : ℝ) = (s + 1 : ℝ) * (max m d : ℝ) := by
    dsimp [M]
    push_cast
    ring
  rw [hM, ← mul_assoc]

/-- Direct $(e (s + 1) m / d)^d$ specialization of `card_mistakeShell_le_pow` when
$1 \le d \le (s + 1) m$. -/
theorem card_mistakeShell_le_pow_of_le {N d s m : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hvc : HasBinaryVCDimLe ℱ d) (hs : HasStarNumberLe ℱ s)
    (hd : 1 ≤ d) (hdm : d ≤ (s + 1) * m) {X : Fin N → 𝒳} {Y : Fin N → ℝ}
    {ℋ : Finset (Fin N → ℝ)} (hℋ : ℋ ⊆ sampleProjection ℱ X)
    (hm : ∀ v ∈ ℋ, (mistakeIndices v Y).card ≤ m) :
    (ℋ.card : ℝ) ≤ (Real.exp 1 * (s + 1 : ℝ) * (m : ℝ) / (d : ℝ)) ^ d := by
  have hcast : (ℋ.card : ℝ) ≤ ∑ j ∈ Finset.range (d + 1), (((s + 1) * m).choose j : ℝ) := by
    rw [Nat.range_succ_eq_Iic]
    exact_mod_cast card_mistakeShell_le_sum_choose hℱ hvc hs hℋ hm
  refine (hcast.trans (ProbabilityTheory.sum_choose_le_exp_mul_div_pow hd hdm)).trans_eq ?_
  push_cast
  ring_nf

/-- Squared-loss formulation of `card_mistakeShell_le_pow` for $\{0, 1\}$ labels $Y$. -/
theorem card_mistakeShell_le_pow_of_sum_sq_le {N d s m : ℕ} {ℱ : Set (𝒳 → ℝ)}
    (hℱ : IsBinaryClass ℱ) (hvc : HasBinaryVCDimLe ℱ d) (hs : HasStarNumberLe ℱ s)
    (hd : 1 ≤ d) {X : Fin N → 𝒳} {Y : Fin N → ℝ} (hY : ∀ i : Fin N, Y i = 0 ∨ Y i = 1)
    {ℋ : Finset (Fin N → ℝ)} (hℋ : ℋ ⊆ sampleProjection ℱ X)
    (hm : ∀ v ∈ ℋ, (∑ i : Fin N, (v i - Y i) ^ 2) ≤ (m : ℝ)) :
    (ℋ.card : ℝ) ≤ (Real.exp 1 * (s + 1 : ℝ) * (max m d : ℝ) / (d : ℝ)) ^ d := by
  refine card_mistakeShell_le_pow (Y := Y) hℱ hvc hs hd hℋ fun v hv ↦ ?_
  have hv_bin : ∀ i : Fin N, v i = 0 ∨ v i = 1 :=
    (isBinaryClass_sampleProjection hℱ X) v (Finset.mem_coe.mpr (hℋ hv))
  exact (card_mistakeIndices_le_iff_sum_sq_sub_le hv_bin hY).mpr (hm v hv)

end MistakeShell

/-! ### 3. Integer Thresholds Versus Pairwise Differences -/

section IntegerThresholds

/-- Pairwise difference class $\mathcal{F} - \mathcal{F} = \{f - g : f, g \in \mathcal{F}\}$. -/
def diffClass {𝒳 : Type*} (ℱ : Set (𝒳 → ℝ)) : Set (𝒳 → ℝ) :=
  { h | ∃ f ∈ ℱ, ∃ g ∈ ℱ, h = f - g }

/-- Definitional expansion of `diffClass`. -/
lemma diffClass_def {𝒳 : Type*} (ℱ : Set (𝒳 → ℝ)) :
    diffClass ℱ = { h | ∃ f ∈ ℱ, ∃ g ∈ ℱ, h = f - g } := rfl

/-- Membership characterization for `diffClass`. -/
@[simp, grind =]
theorem mem_diffClass_iff {𝒳 : Type*} {ℱ : Set (𝒳 → ℝ)} {h : 𝒳 → ℝ} :
    h ∈ diffClass ℱ ↔ ∃ f ∈ ℱ, ∃ g ∈ ℱ, h = f - g := Iff.rfl

/-- Monotonicity of `diffClass` under $\mathcal{F} \subseteq \mathcal{G}$. -/
theorem diffClass_mono {𝒳 : Type*} {ℱ 𝒢 : Set (𝒳 → ℝ)} (hsub : ℱ ⊆ 𝒢) :
    diffClass ℱ ⊆ diffClass 𝒢 := by
  rintro _ ⟨f, hf, g, hg, rfl⟩
  exact ⟨f, hsub hf, g, hsub hg, rfl⟩

/-- Integer threshold indicator $x \mapsto \mathbf{1}(x \ge t)$ on $\mathbb{Z}$. -/
def intThreshold (t : ℤ) : ℤ → ℝ :=
  fun x ↦ if t ≤ x then 1 else 0

/-- Integer singleton indicator $x \mapsto \mathbf{1}(x = t)$ on $\mathbb{Z}$. -/
def intSingleton (t : ℤ) : ℤ → ℝ :=
  fun x ↦ if x = t then 1 else 0

/-- Class of integer threshold indicators
$\mathcal{F} = \{x \mapsto \mathbf{1}(x \ge t) : t \in \mathbb{Z}\}$. -/
def intThresholds : Set (ℤ → ℝ) :=
  { f | ∃ t : ℤ, ∀ x : ℤ, f x = if t ≤ x then 1 else 0 }

/-- Definitional expansion of `intThresholds`. -/
lemma intThresholds_def :
    intThresholds = { f | ∃ t : ℤ, ∀ x : ℤ, f x = if t ≤ x then 1 else 0 } := rfl

/-- Membership characterization for `intThresholds`. -/
@[simp, grind =]
theorem mem_intThresholds_iff {f : ℤ → ℝ} :
    f ∈ intThresholds ↔ ∃ t : ℤ, ∀ x : ℤ, f x = if t ≤ x then 1 else 0 := Iff.rfl

/-- Every `intThreshold t` belongs to `intThresholds`. -/
theorem intThreshold_mem_intThresholds (t : ℤ) : intThreshold t ∈ intThresholds :=
  ⟨t, fun _ ↦ rfl⟩

/-- Class of integer singleton indicators
$\mathcal{G} = \{x \mapsto \mathbf{1}(x = t) : t \in \mathbb{Z}\}$. -/
def intSingletons : Set (ℤ → ℝ) :=
  { g | ∃ t : ℤ, ∀ x : ℤ, g x = if x = t then 1 else 0 }

/-- Definitional expansion of `intSingletons`. -/
lemma intSingletons_def :
    intSingletons = { g | ∃ t : ℤ, ∀ x : ℤ, g x = if x = t then 1 else 0 } := rfl

/-- Membership characterization for `intSingletons`. -/
@[simp, grind =]
theorem mem_intSingletons_iff {g : ℤ → ℝ} :
    g ∈ intSingletons ↔ ∃ t : ℤ, ∀ x : ℤ, g x = if x = t then 1 else 0 := Iff.rfl

/-- Every `intSingleton t` belongs to `intSingletons`. -/
theorem intSingleton_mem_intSingletons (t : ℤ) : intSingleton t ∈ intSingletons :=
  ⟨t, fun _ ↦ rfl⟩

/-- `intThresholds` is a binary function class on $\mathbb{Z}$. -/
theorem isBinaryClass_intThresholds : IsBinaryClass intThresholds := by
  rintro f ⟨t, hf⟩ x
  rw [hf x]
  by_cases h : t ≤ x <;> simp [h]

/-- `intSingletons` is a binary function class on $\mathbb{Z}$. -/
theorem isBinaryClass_intSingletons : IsBinaryClass intSingletons := by
  rintro g ⟨t, hg⟩ x
  rw [hg x]
  by_cases h : x = t <;> simp [h]

private lemma monotone_of_mem_intThresholds {f : ℤ → ℝ} (hf : f ∈ intThresholds) : Monotone f := by
  obtain ⟨t, hEq⟩ := hf
  intro a b hab
  rw [hEq a, hEq b]
  split_ifs with ha hb
  · exact le_rfl
  · exact False.elim (hb (ha.trans hab))
  · norm_num
  · exact le_rfl

/-- `intThresholds` shatters no $2$-tuple in $\mathbb{Z}$. -/
theorem hasBinaryVCDimLe_intThresholds_one : HasBinaryVCDimLe intThresholds 1 := by
  intro x hshat
  have hne : x 0 ≠ x 1 := fun h ↦ Fin.zero_ne_one (hshat.injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨f, hf, hEq⟩ := hshat ![true, false]
    have h0 : f (x 0) = 1 := by simpa using hEq 0
    have h1 : f (x 1) = 0 := by simpa using hEq 1
    have hle := monotone_of_mem_intThresholds hf hlt.le
    linarith
  · obtain ⟨f, hf, hEq⟩ := hshat ![false, true]
    have h0 : f (x 0) = 0 := by simpa using hEq 0
    have h1 : f (x 1) = 1 := by simpa using hEq 1
    have hle := monotone_of_mem_intThresholds hf hgt.le
    linarith

/-- The integer threshold class `intThresholds` has binary VC dimension equal to $1$. -/
theorem binaryVCDim_intThresholds : binaryVCDim intThresholds = 1 := by
  refine le_antisymm (binaryVCDim_le_coe_iff.mpr hasBinaryVCDimLe_intThresholds_one) ?_
  have hshat : ShattersBinary intThresholds (fun _ : Fin 1 ↦ (0 : ℤ)) := by
    intro b
    cases hb : b 0
    · refine ⟨intThreshold 1, intThreshold_mem_intThresholds 1, fun i ↦ ?_⟩
      rw [Fin.eq_zero i, hb]
      simp [intThreshold]
    · refine ⟨intThreshold 0, intThreshold_mem_intThresholds 0, fun i ↦ ?_⟩
      rw [Fin.eq_zero i, hb]
      simp [intThreshold]
  exact hshat.coe_le_binaryVCDim

/-- Explicit size-$2$ star witness for `intThresholds` on $(0, 1)$ with center
$\mathbf{1}_{x \ge 1}$ and spokes $\mathbf{1}_{x \ge 0}, \mathbf{1}_{x \ge 2}$. -/
theorem isStarWitness_intThresholds_two :
    IsStarWitness intThresholds ![0, 1] (intThreshold 1) ![intThreshold 0, intThreshold 2] := by
  refine ⟨?_, intThreshold_mem_intThresholds 1, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact intThreshold_mem_intThresholds 0
    · exact intThreshold_mem_intThresholds 2
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [intThreshold]

/-- `intThresholds` has star number at most $2$: on any $3$ distinct sorted integers
$x_{i_0} < x_{i_1} < x_{i_2}$, monotonicity of thresholds prevents simultaneously flipping only the
left endpoint or only the right endpoint depending on the middle value of $f_0$. -/
theorem hasStarNumberLe_intThresholds_two : HasStarNumberLe intThresholds 2 := by
  rw [hasStarNumberLe_iff_not_isStarWitness_succ]
  intro x f₀ f ⟨hx, hf₀, hf, hiff⟩
  let σ : Equiv.Perm (Fin 3) := Tuple.sort x
  have hstrict : StrictMono (x ∘ σ) :=
    (Tuple.monotone_sort x).strictMono_of_injective (hx.comp σ.injective)
  let i₀ : Fin 3 := σ 0
  let i₁ : Fin 3 := σ 1
  let i₂ : Fin 3 := σ 2
  have h01 : x i₀ < x i₁ := hstrict (by decide : (0 : Fin 3) < 1)
  have h12 : x i₁ < x i₂ := hstrict (by decide : (1 : Fin 3) < 2)
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ (by decide : (1 : Fin 3) ≠ 0) (σ.injective h)
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (σ.injective h)
  have hf₀_mono := monotone_of_mem_intThresholds hf₀
  rcases isBinaryClass_intThresholds f₀ hf₀ (x i₁) with hmid0 | hmid1
  · have hleft0 : f₀ (x i₀) = 0 := by
      rcases isBinaryClass_intThresholds f₀ hf₀ (x i₀) with h0 | h1
      · exact h0
      · linarith [hf₀_mono h01.le]
    have hflip : f₀ (x i₀) ≠ f i₀ (x i₀) := (hiff i₀ i₀).mpr rfl
    have hkeep : f₀ (x i₁) = f i₀ (x i₁) := by
      by_contra hne
      exact hi₁₀ ((hiff i₀ i₁).mp hne)
    have hfi₀_0 : f i₀ (x i₀) = 1 := by
      rcases isBinaryClass_intThresholds (f i₀) (hf i₀) (x i₀) with h0 | h1
      · exact False.elim (hflip (hleft0.trans h0.symm))
      · exact h1
    have hfi₀_1 : f i₀ (x i₁) = 0 := hkeep.symm.trans hmid0
    linarith [monotone_of_mem_intThresholds (hf i₀) h01.le]
  · have hright1 : f₀ (x i₂) = 1 := by
      rcases isBinaryClass_intThresholds f₀ hf₀ (x i₂) with h0 | h1
      · linarith [hf₀_mono h12.le]
      · exact h1
    have hflip : f₀ (x i₂) ≠ f i₂ (x i₂) := (hiff i₂ i₂).mpr rfl
    have hkeep : f₀ (x i₁) = f i₂ (x i₁) := by
      by_contra hne
      exact hi₁₂ ((hiff i₂ i₁).mp hne)
    have hfi₂_2 : f i₂ (x i₂) = 0 := by
      rcases isBinaryClass_intThresholds (f i₂) (hf i₂) (x i₂) with h0 | h1
      · exact h0
      · exact False.elim (hflip (hright1.trans h1.symm))
    have hfi₂_1 : f i₂ (x i₁) = 1 := hkeep.symm.trans hmid1
    linarith [monotone_of_mem_intThresholds (hf i₂) h12.le]

/-- The integer threshold class `intThresholds` has exact star number $2$. -/
theorem starNumber_intThresholds : starNumber intThresholds = 2 :=
  le_antisymm (starNumber_le_coe_iff.mpr hasStarNumberLe_intThresholds_two)
    isStarWitness_intThresholds_two.coe_le_starNumber

/-- Every integer singleton indicator $\mathbf{1}_{x = t} = \mathbf{1}_{x \ge t} -
\mathbf{1}_{x \ge t + 1}$ belongs to `diffClass intThresholds`. -/
theorem intSingletons_subset_diffClass_intThresholds :
    intSingletons ⊆ diffClass intThresholds := by
  rintro g ⟨t, hg⟩
  refine ⟨intThreshold t, intThreshold_mem_intThresholds t,
    intThreshold (t + 1), intThreshold_mem_intThresholds (t + 1), funext fun x ↦ ?_⟩
  rw [hg x, Pi.sub_apply, intThreshold, intThreshold]
  split_ifs with h1 h2 h3
  · omega
  · ring
  · omega
  · omega
  · ring
  · omega
  · omega
  · ring

/-- `intSingletons` admits a star witness of every finite size $s \in \mathbb{N}$: center
$\mathbf{1}_{x = 0}$ and spokes $\mathbf{1}_{x = i + 1}$ on points $x_i = i + 1$. -/
theorem exists_isStarWitness_intSingletons (s : ℕ) :
    ∃ (x : Fin s → ℤ) (g₀ : ℤ → ℝ) (g : Fin s → ℤ → ℝ), IsStarWitness intSingletons x g₀ g := by
  refine ⟨fun i ↦ (i.val : ℤ) + 1, intSingleton 0, fun i ↦ intSingleton ((i.val : ℤ) + 1),
    ?_, intSingleton_mem_intSingletons 0, fun i ↦ intSingleton_mem_intSingletons _, ?_⟩
  · intro i j hij
    have hij' : (i.val : ℤ) = (j.val : ℤ) := by dsimp at hij; linarith
    exact Fin.ext (Nat.cast_injective hij')
  · intro i j
    have hj_ne : (j.val : ℤ) + 1 ≠ 0 := by positivity
    simp only [intSingleton, hj_ne, ↓reduceIte]
    by_cases hji : j = i
    · subst hji
      simp
    · have hval_ne : (j.val : ℤ) + 1 ≠ (i.val : ℤ) + 1 := fun h ↦
        hji (Fin.ext (Nat.cast_injective (R := ℤ) (by linarith)))
      simp [hji, hval_ne]

/-- `intSingletons` fails `HasStarNumberLe` at every finite bound $s \in \mathbb{N}$. -/
theorem not_hasStarNumberLe_intSingletons (s : ℕ) : ¬ HasStarNumberLe intSingletons s := by
  obtain ⟨x, g₀, g, hstar⟩ := exists_isStarWitness_intSingletons (s + 1)
  exact fun hs ↦ by have := hs x g₀ g hstar; omega

/-- The singleton indicator class `intSingletons` has infinite star number (`⊤`). -/
theorem starNumber_intSingletons : starNumber intSingletons = ⊤ := by
  cases h : starNumber intSingletons with
  | top => rfl
  | coe s =>
    exact False.elim
      (not_hasStarNumberLe_intSingletons s (starNumber_le_coe_iff.mp (le_of_eq h)))

/-- The pairwise difference class `diffClass intThresholds` ($\mathcal{F} - \mathcal{F}$) has
infinite star number (`⊤`), strictly separating the local complexity of $\mathcal{F} - \mathcal{F}$
from that of $\mathcal{F}$ (`starNumber intThresholds = 2`). -/
theorem starNumber_diffClass_intThresholds : starNumber (diffClass intThresholds) = ⊤ :=
  eq_top_iff.mpr (starNumber_intSingletons ▸
    starNumber_mono intSingletons_subset_diffClass_intThresholds)

end IntegerThresholds

end Papers.arxiv_2306_17151
