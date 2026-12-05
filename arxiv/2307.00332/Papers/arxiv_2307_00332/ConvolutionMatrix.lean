module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Liu, "Homomorphism of independent
   random variable convolution and matrix multiplication", arXiv:2307.00332,
   https://arxiv.org/abs/2307.00332. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.RepresentationTheory.Character.GroupFourier
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.PNat.Interval
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.HasLaw

/-!
# Convolution Matrices of Random Variables on Finite Groups

Formalizes the Cayley left-translation permutation matrix representation of a finite group $G$,
the convolution matrix $\mathrm{Con}(X) = \sum_{g \in G} \mathbb{P}[X = g] P_{\sigma_g}$, its
double stochasticity, linear independence of the Cayley permutation matrices, and the fundamental
homomorphism property $\mathrm{Con}(X \cdot Y) = \mathrm{Con}(X)\,\mathrm{Con}(Y)$ for
independent random variables.

## Main declarations

- `Papers.arxiv_2307_00332.cayleyLeftPerm`: Cayley's left-translation homomorphism
  `G →* Equiv.Perm G`, with `cayleyLeftPerm_def` and `cayleyLeftPerm_apply`.
- `Papers.arxiv_2307_00332.cayleySubgroup` and `Papers.arxiv_2307_00332.cayleyEquiv`:
  the Cayley permutation subgroup of `Equiv.Perm G` (`cayleySubgroup_def`,
  `mem_cayleySubgroup_iff`) and the group isomorphism `G ≃* cayleySubgroup G`
  (`cayleyEquiv_def`, `cayleyEquiv_apply`, `cayleyEquiv_symm_apply`).
- `Papers.arxiv_2307_00332.leftPermMatrix`: the permutation matrix homomorphism
  `G →* Matrix G G ℝ`, with `leftPermMatrix_apply`, `linearIndependent_leftPermMatrix`, and
  `sum_leftPermMatrix`.
- `Papers.arxiv_2307_00332.distConvMatrix` and `Papers.arxiv_2307_00332.convMatrix`:
  convolution matrices of distributions and random variables, with `distConvMatrix_eq_sum`,
  `convMatrix_eq_sum`, `real_eq_map_real_singleton`, `convMatrix_mem_doublyStochastic`,
  `convMatrix_mul_of_indepFun`, `aemeasurable_process`, `indepFun_process_succ`, and
  `convMatrix_process_pow`.
- `Papers.arxiv_2307_00332.erratum_leftPermMatrix_swap_ne_one`: counterexample on
  `Equiv.Perm (Fin 3)` illustrating the proof-step index order in `arXiv:2307.00332`.

## Source correspondence

- `convolution.tex`, Section "The Result":
  - Cayley embedding and permutation matrices $P_{\sigma_k}$: `cayleyLeftPerm`, `cayleyEquiv`,
    `leftPermMatrix`, `leftPermMatrix_apply`.
  - Convolution matrix $Con(X)$ and double stochasticity: `convMatrix`,
    `convMatrix_mem_doublyStochastic`.
  - `\label{lem:conv_matrix}`: `convMatrix_mul_of_indepFun`.
  - Proof of `\label{thm-limiting}` (linear independence and sum to $J$):
    `linearIndependent_leftPermMatrix`, `sum_leftPermMatrix`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2307_00332

section CayleyAndPermMatrix

/-- Cayley's left-translation homomorphism sending $g \in G$ to left multiplication
$x \mapsto g x$ in `Equiv.Perm G`. -/
def cayleyLeftPerm (G : Type*) [Group G] : G →* Equiv.Perm G :=
  MulAction.toPermHom G G

theorem cayleyLeftPerm_def (G : Type*) [Group G] :
    cayleyLeftPerm G = MulAction.toPermHom G G := rfl

@[simp, grind =]
theorem cayleyLeftPerm_apply {G : Type*} [Group G] (g x : G) :
    cayleyLeftPerm G g x = g * x := rfl

/-- Cayley's left-translation homomorphism is injective. -/
theorem cayleyLeftPerm_injective (G : Type*) [Group G] :
    Function.Injective (cayleyLeftPerm G) := by
  intro g h hgh
  have h1 := congrArg (fun σ : Equiv.Perm G ↦ σ 1) hgh
  simpa using h1

/-- The image subgroup $\Sigma \le \mathrm{Perm}(G)$ of left translations of $G$. -/
def cayleySubgroup (G : Type*) [Group G] : Subgroup (Equiv.Perm G) :=
  (cayleyLeftPerm G).range

theorem cayleySubgroup_def (G : Type*) [Group G] :
    cayleySubgroup G = (cayleyLeftPerm G).range := rfl

@[simp, grind =]
theorem mem_cayleySubgroup_iff {G : Type*} [Group G] (σ : Equiv.Perm G) :
    σ ∈ cayleySubgroup G ↔ ∃ g : G, cayleyLeftPerm G g = σ := Iff.rfl

/-- Cayley's isomorphism $G \simeq* \Sigma$ onto the subgroup of left translations. -/
noncomputable def cayleyEquiv (G : Type*) [Group G] : G ≃* cayleySubgroup G :=
  MonoidHom.ofInjective (cayleyLeftPerm_injective G)

theorem cayleyEquiv_def (G : Type*) [Group G] :
    cayleyEquiv G = MonoidHom.ofInjective (cayleyLeftPerm_injective G) := rfl

@[simp, grind =]
theorem cayleyEquiv_apply {G : Type*} [Group G] (g : G) :
    ((cayleyEquiv G g : cayleySubgroup G) : Equiv.Perm G) = cayleyLeftPerm G g :=
  MonoidHom.ofInjective_apply (cayleyLeftPerm_injective G)

@[simp, grind =]
theorem cayleyEquiv_symm_apply {G : Type*} [Group G] (g : G) :
    (cayleyEquiv G).symm ⟨cayleyLeftPerm G g, ⟨g, rfl⟩⟩ = g := by
  have heq : (⟨cayleyLeftPerm G g, ⟨g, rfl⟩⟩ : cayleySubgroup G) = cayleyEquiv G g := by
    apply Subtype.ext
    exact (cayleyEquiv_apply g).symm
  rw [heq, (cayleyEquiv G).symm_apply_apply g]

/-- The left-translation permutation matrix homomorphism $g \mapsto P_{\sigma_g}$ for a finite
group $G$, where $(P_{\sigma_g})_{i,j} = 1$ if $i = g j$ and $0$ otherwise. -/
noncomputable def leftPermMatrix (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    G →* Matrix G G ℝ :=
  Matrix.permMatrixHom.comp (cayleyLeftPerm G)

theorem leftPermMatrix_def (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    leftPermMatrix G = Matrix.permMatrixHom.comp (cayleyLeftPerm G) := rfl

@[simp, grind =]
theorem leftPermMatrix_apply {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g i j : G) :
    leftPermMatrix G g i j = if i = g * j then 1 else 0 := by
  simp only [leftPermMatrix, MonoidHom.comp_apply, Matrix.permMatrixHom_apply,
    Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply, Equiv.Perm.coe_inv]
  have hiff : j = (cayleyLeftPerm G g).symm i ↔ i = g * j := by
    rw [Equiv.eq_symm_apply, cayleyLeftPerm_apply, eq_comm]
  by_cases hij : i = g * j
  · have hj : j = (cayleyLeftPerm G g).symm i := hiff.mpr hij
    rw [← hj, Pi.single_eq_same]
    exact (ite_eq_left_iff.mpr fun hc ↦ absurd hij hc).symm
  · have hj : j ≠ (cayleyLeftPerm G g).symm i := mt hiff.mp hij
    rw [Pi.single_apply, ite_eq_right_iff.mpr fun hc ↦ absurd hc hj]
    exact (ite_eq_right_iff.mpr fun hc ↦ absurd hc hij).symm

/-- Entry `(i, j)` of `leftPermMatrix G g` equals `1` if and only if `g = i * j⁻¹`. -/
theorem leftPermMatrix_apply_eq_one_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g i j : G) :
    leftPermMatrix G g i j = 1 ↔ g = i * j⁻¹ := by
  rw [leftPermMatrix_apply]
  split_ifs with h
  · simp [h, mul_inv_cancel_right]
  · refine ⟨fun h0 ↦ absurd h0 zero_ne_one, fun hg ↦ False.elim (h ?_)⟩
    simp [hg]

/-- For every pair `(i, j)` in `G`, there exists a unique `g : G` such that
`leftPermMatrix G g i j = 1`. -/
theorem existsUnique_leftPermMatrix_eq_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (i j : G) :
    ∃! g : G, leftPermMatrix G g i j = 1 :=
  ⟨i * j⁻¹, (leftPermMatrix_apply_eq_one_iff (i * j⁻¹) i j).mpr rfl,
    fun g hg ↦ (leftPermMatrix_apply_eq_one_iff g i j).mp hg⟩

/-- Every Cayley left-translation permutation matrix is doubly stochastic. -/
theorem leftPermMatrix_mem_doublyStochastic {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) : leftPermMatrix G g ∈ doublyStochastic ℝ G := by
  simp [leftPermMatrix, Matrix.permMatrixHom_apply]

/-- The sum of all left-translation permutation matrices is the all-ones matrix $J$. -/
theorem sum_leftPermMatrix (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    ∑ g : G, leftPermMatrix G g = Matrix.of (fun _ _ : G ↦ (1 : ℝ)) := by
  ext i j
  simp only [Matrix.sum_apply, leftPermMatrix_apply, Matrix.of_apply]
  have heq : (∑ g : G, if i = g * j then (1 : ℝ) else 0) =
      ∑ g : G, if g = i * j⁻¹ then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun g _ ↦ by
      congr 1; exact propext ⟨fun h ↦ by rw [h, mul_inv_cancel_right], fun h ↦ by simp [h]⟩
  rw [heq, Finset.sum_ite_eq']
  simp

/-- The family of left-translation permutation matrices `{P_{\sigma_g} : g ∈ G}` is linearly
independent over `ℝ`. -/
theorem linearIndependent_leftPermMatrix (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    LinearIndependent ℝ (leftPermMatrix G) := by
  rw [linearIndependent_iff']
  intro s c hc g hg
  have h1 := congrFun₂ hc g 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    leftPermMatrix_apply, mul_one] at h1
  have heq : ∑ x ∈ s, c x * (if g = x then (1 : ℝ) else 0) = c g := by
    have hsplit : ∀ x ∈ s, c x * (if g = x then (1 : ℝ) else 0) = if x = g then c x else 0 := by
      intro x _
      by_cases hxg : x = g
      · subst hxg; simp
      · simp [hxg, Ne.symm hxg]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_eq']
    simp [hg]
  rwa [heq] at h1

/-- Counterexample on $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\ 3)$ to the reversed index formula
$g_k = g_j \cdot g_i^{-1}$ for left-translation permutation matrices: for $g_i = (0\,1)$ and
$g_j = (0\,2)$, taking $g_k = g_j \cdot g_i^{-1}$ yields
`leftPermMatrix (Equiv.Perm (Fin 3)) g_k g_i g_j = 0 ≠ 1`, whereas $g_k' = g_i \cdot g_j^{-1}$
gives entry `1`. -/
theorem erratum_leftPermMatrix_swap_ne_one :
    let gi : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let gj : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    leftPermMatrix (Equiv.Perm (Fin 3)) (gj * gi⁻¹) gi gj = 0 ∧
      leftPermMatrix (Equiv.Perm (Fin 3)) (gi * gj⁻¹) gi gj = 1 := by
  intro gi gj
  refine ⟨?_, (leftPermMatrix_apply_eq_one_iff (gi * gj⁻¹) gi gj).mpr rfl⟩
  rw [leftPermMatrix_apply]
  exact ite_eq_right_iff.mpr (by decide)

end CayleyAndPermMatrix

section DistConvMatrix

variable {G : Type*} [Group G] [Fintype G]

/-- The convolution matrix $\sum_{g \in G} \mu(g) P_{\sigma_g}$ of a weight function
$\mu : G \to \mathbb{R}$. -/
noncomputable def distConvMatrix (μ : G → ℝ) : Matrix G G ℝ :=
  let _ := Classical.decEq G
  ∑ g : G, μ g • leftPermMatrix G g

theorem distConvMatrix_def (μ : G → ℝ) :
    distConvMatrix μ = let _ := Classical.decEq G; ∑ g : G, μ g • leftPermMatrix G g := rfl

private lemma sum_smul_leftPermMatrix_apply [DecidableEq G] (μ : G → ℝ) (i j : G) :
    (∑ g : G, μ g • leftPermMatrix G g) i j = μ (i * j⁻¹) := by
  rw [Matrix.sum_apply]
  have heq : (∑ g : G, (μ g • leftPermMatrix G g) i j) =
      ∑ g : G, if g = i * j⁻¹ then μ g else 0 :=
    Finset.sum_congr rfl fun g _ ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, leftPermMatrix_apply]
      by_cases h : i = g * j
      · have hg : g = i * j⁻¹ := by rw [h, mul_inv_cancel_right]
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd hg hc, mul_one]
      · have hg : g ≠ i * j⁻¹ := fun hg' ↦ h (by simp [hg'])
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hg, mul_zero]
  rw [heq, Finset.sum_ite_eq']
  simp

@[simp, grind =]
theorem distConvMatrix_apply (μ : G → ℝ) (i j : G) :
    distConvMatrix μ i j = μ (i * j⁻¹) := by
  classical
  exact sum_smul_leftPermMatrix_apply μ i j

/-- With an explicit `[DecidableEq G]` instance, `distConvMatrix μ` agrees with the weighted sum
$\sum_{g \in G} \mu(g) P_{\sigma_g}$. -/
theorem distConvMatrix_eq_sum [DecidableEq G] (μ : G → ℝ) :
    distConvMatrix μ = ∑ g : G, μ g • leftPermMatrix G g := by
  ext i j
  rw [distConvMatrix_apply, sum_smul_leftPermMatrix_apply]

/-- The map `distConvMatrix : (G → ℝ) → Matrix G G ℝ` is injective. -/
theorem distConvMatrix_injective :
    Function.Injective (distConvMatrix (G := G)) := by
  intro μ ν h
  ext g
  simpa using congrFun₂ h g 1

/-- The convolution matrix of any finite probability distribution is doubly stochastic. -/
theorem distConvMatrix_mem_doublyStochastic [DecidableEq G] {μ : G → ℝ} (hμ : IsProbDist μ) :
    distConvMatrix μ ∈ doublyStochastic ℝ G := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ by simp [hμ.nonneg _], fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [distConvMatrix_apply]
    exact (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft i)) μ).trans hμ.sum_eq_one
  · simp only [distConvMatrix_apply]
    exact (Equiv.sum_comp (Equiv.mulRight j⁻¹) μ).trans hμ.sum_eq_one

/-- `distConvMatrix μ` is entrywise strictly positive if and only if `μ` is strictly positive on
every element of `G`. -/
theorem distConvMatrix_pos_iff {μ : G → ℝ} :
    (∀ i j : G, 0 < distConvMatrix μ i j) ↔ ∀ g : G, 0 < μ g := by
  refine ⟨fun h g ↦ by simpa using h g 1, fun h i j ↦ by simp [h _]⟩

/-- Homomorphism from group convolution to matrix multiplication:
`distConvMatrix (groupConv μ ν) = distConvMatrix μ * distConvMatrix ν`. -/
theorem distConvMatrix_groupConv (μ ν : G → ℝ) :
    distConvMatrix (TauCeti.groupConv μ ν) = distConvMatrix μ * distConvMatrix ν := by
  ext i j
  rw [distConvMatrix_apply, TauCeti.groupConv_apply, Matrix.mul_apply]
  refine (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft i))
    fun y ↦ μ y * ν (y⁻¹ * (i * j⁻¹))).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, distConvMatrix_apply]
  congr 2
  group

/-- Convolution powers correspond to matrix powers:
`distConvMatrix (groupConvPow μ m) = distConvMatrix μ ^ m`. -/
theorem distConvMatrix_groupConvPow [DecidableEq G] (μ : G → ℝ) (m : ℕ) :
    distConvMatrix (TauCeti.groupConvPow μ m) = distConvMatrix μ ^ m := by
  induction m with
  | zero =>
    ext i j
    rw [distConvMatrix_apply, TauCeti.groupConvPow_zero, pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : i * j⁻¹ ≠ 1 := fun h1 ↦ h (mul_inv_eq_one.mp h1)
      simp [h, Pi.single_eq_of_ne hne]
  | succ m ih =>
    rw [TauCeti.groupConvPow_succ, distConvMatrix_groupConv, ih, pow_succ']

/-- The convolution matrix of the uniform distribution `TauCeti.uniformProb G` is the complete
consensus matrix `Matrix.completeConsensus G = |G|⁻¹ • J`. -/
theorem distConvMatrix_uniformProb :
    distConvMatrix (TauCeti.uniformProb G) = Matrix.completeConsensus G := by
  ext i j
  simp [distConvMatrix_apply, TauCeti.uniformProb_apply, Matrix.completeConsensus_apply]

end DistConvMatrix

section ConvMatrix

section RawDef
variable {Ω G : Type*} [Fintype G]

/-- The convolution matrix $\mathrm{Con}(X) = \sum_{g \in G} \mathbb{P}[X = g] P_{\sigma_g}$ of a
$G$-valued random variable $X$ on $(\Omega, P)$. -/
noncomputable def convMatrix [Group G] [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → G) :
    Matrix G G ℝ :=
  distConvMatrix (fun g ↦ P.real {ω | X ω = g})

omit [Fintype G] in
theorem convMatrix_def [Group G] [Fintype G] [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → G) :
    convMatrix P X = distConvMatrix (fun g ↦ P.real {ω | X ω = g}) := rfl

@[simp, grind =]
theorem convMatrix_apply [Group G] [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → G) (i j : G) :
    convMatrix P X i j = P.real {ω | X ω = i * j⁻¹} :=
  distConvMatrix_apply _ i j

/-- With an explicit `[DecidableEq G]` instance, `convMatrix P X` equals
$\sum_{g \in G} \mathbb{P}[X = g] P_{\sigma_g}$. -/
theorem convMatrix_eq_sum [Group G] [DecidableEq G] [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → G) :
    convMatrix P X = ∑ g : G, P.real {ω | X ω = g} • leftPermMatrix G g :=
  distConvMatrix_eq_sum _
end RawDef

section MeasurableLaw

variable {Ω G : Type*} [MeasurableSpace Ω] [Group G]
variable [MeasurableSpace G] [MeasurableSingletonClass G]

omit [Group G] in
private lemma measure_preimage_singleton_eq_map (P : Measure Ω) {X : Ω → G}
    (hX : AEMeasurable X P) (g : G) :
    P {ω | X ω = g} = (P.map X) {g} := by
  rw [Measure.map_apply_of_aemeasurable hX (measurableSet_singleton g)]
  rfl

omit [Group G] in
/-- For an `AEMeasurable` $G$-valued random variable $X$, `P.real {ω | X ω = g}` equals
`(P.map X).real {g}`. -/
theorem real_eq_map_real_singleton (P : Measure Ω) {X : Ω → G}
    (hX : AEMeasurable X P) (g : G) :
    P.real {ω | X ω = g} = (P.map X).real {g} := by
  rw [Measure.real_def, Measure.real_def, measure_preimage_singleton_eq_map P hX g]

omit [Group G] in
/-- The point-mass probability vector `fun g ↦ P.real {ω | X ω = g}` is an `IsProbDist`
whenever `P` is a probability measure and `X` is `AEMeasurable`. -/
theorem isProbDist_law_real [Fintype G] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → G}
    (hX : AEMeasurable X P) :
    IsProbDist (fun g ↦ P.real {ω | X ω = g}) := by
  refine ⟨fun g ↦ measureReal_nonneg, ?_⟩
  simp_rw [real_eq_map_real_singleton P hX]
  rw [sum_measureReal_singleton Finset.univ, Finset.coe_univ, probReal_univ]

/-- The convolution matrix `convMatrix P X` is doubly stochastic. -/
theorem convMatrix_mem_doublyStochastic [Fintype G] [DecidableEq G]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → G} (hX : AEMeasurable X P) :
    convMatrix P X ∈ doublyStochastic ℝ G :=
  distConvMatrix_mem_doublyStochastic (isProbDist_law_real P hX)

/-- Identically distributed random variables have the same convolution matrix. -/
theorem convMatrix_eq_of_identDistrib [Fintype G]
    {P : Measure Ω} {X Y : Ω → G} (hXY : IdentDistrib X Y P P) :
    convMatrix P X = convMatrix P Y := by
  ext i j
  rw [convMatrix_apply, convMatrix_apply,
    real_eq_map_real_singleton P hXY.aemeasurable_fst,
    real_eq_map_real_singleton P hXY.aemeasurable_snd,
    hXY.map_eq]

private lemma discrete_measurableMul₂ [Finite G] : MeasurableMul₂ G := by
  have : DiscreteMeasurableSpace G := MeasurableSingletonClass.toDiscreteMeasurableSpace
  exact ⟨Measurable.of_discrete⟩

/-- **Homomorphism of convolution and matrix multiplication**: for two independent
random variables $X, Y$ over a finite group $G$, $\mathrm{Con}(X \cdot Y) =
\mathrm{Con}(X)\,\mathrm{Con}(Y)$. -/
theorem convMatrix_mul_of_indepFun [Fintype G] (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → G} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hXY : IndepFun X Y P) :
    convMatrix P (X * Y) = convMatrix P X * convMatrix P Y := by
  classical
  have : MeasurableMul₂ G := discrete_measurableMul₂
  have hlawX : HasLaw X (P.map X) P := hasLaw_map hX
  have hlawY : HasLaw Y (P.map Y) P := hasLaw_map hY
  have hlawMul : HasLaw (X * Y) ((P.map X) ∗ₘ (P.map Y)) P := hXY.hasLaw_mul hlawX hlawY
  have hlaw_conv : (fun g ↦ P.real {ω | (X * Y) ω = g}) =
      TauCeti.groupConv (fun g ↦ P.real {ω | X ω = g}) (fun g ↦ P.real {ω | Y ω = g}) := by
    ext g
    rw [real_eq_map_real_singleton P hlawMul.aemeasurable, hlawMul.map_eq, TauCeti.groupConv_apply]
    have hm : ((P.map X) ∗ₘ (P.map Y)) {g} =
        ∑ y : G, (P.map X) {y} * (P.map Y) {y⁻¹ * g} := by
      rw [Measure.mconv, Measure.map_apply measurable_mul (measurableSet_singleton g)]
      have hset : (fun p : G × G ↦ p.1 * p.2) ⁻¹' {g} =
          ⋃ y : G, ({y} ×ˢ ({y⁻¹ * g} : Set G)) := by
        ext ⟨a, b⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_prod]
        exact ⟨fun hab ↦ ⟨a, rfl, by rw [← hab, inv_mul_cancel_left]⟩,
          fun ⟨y, hy, hb⟩ ↦ by rw [hy, hb, mul_inv_cancel_left]⟩
      rw [hset, measure_iUnion]
      · rw [tsum_fintype]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Measure.prod_prod]
      · intro y₁ y₂ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro ⟨a, b⟩ ⟨ha1, _⟩ ⟨ha2, _⟩
        have ha1' : a = y₁ := by simpa using ha1
        have ha2' : a = y₂ := by simpa using ha2
        exact hne (ha1'.symm.trans ha2')
      · intro y
        exact (measurableSet_singleton y).prod (measurableSet_singleton _)
    simp_rw [real_eq_map_real_singleton P hX, real_eq_map_real_singleton P hY, Measure.real_def, hm]
    have hsum_top : ∀ y : G, (P.map X) {y} * (P.map Y) {y⁻¹ * g} ≠ ⊤ := fun y ↦
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    rw [ENNReal.toReal_sum (fun y _ ↦ hsum_top y)]
    refine Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul
  rw [convMatrix_def, convMatrix_def, convMatrix_def, hlaw_conv, distConvMatrix_groupConv]

private noncomputable def prodIic (ξ : ℕ+ → Ω → G) : ℕ → Ω → G
  | 0 => fun _ ↦ 1
  | n + 1 => fun ω ↦ prodIic ξ n ω * ξ ⟨n + 1, Nat.succ_pos n⟩ ω

omit [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSingletonClass G] in
private lemma prodIic_eq_process {ξ X : ℕ+ → Ω → G}
    (hX_one : X 1 = ξ 1) (hX_succ : ∀ m : ℕ+, X (m + 1) = X m * ξ (m + 1)) :
    ∀ n : ℕ, ∀ hn : 1 ≤ n, X ⟨n, hn⟩ = prodIic ξ n
  | 0, hn => absurd hn (by omega)
  | 1, _ => by
    ext ω
    change X 1 ω = 1 * ξ 1 ω
    rw [hX_one, one_mul]
  | n + 2, _ => by
    have ih := prodIic_eq_process hX_one hX_succ (n + 1) (Nat.succ_pos n)
    ext ω
    have hstep := congrFun (hX_succ ⟨n + 1, Nat.succ_pos n⟩) ω
    change X ⟨n + 2, Nat.succ_pos (n + 1)⟩ ω =
      prodIic ξ (n + 1) ω * ξ ⟨n + 2, Nat.succ_pos (n + 1)⟩ ω
    rw [← ih]
    exact hstep

omit [MeasurableSpace Ω] in
private lemma prodIic_factors_through [Finite G] (ξ : ℕ+ → Ω → G) (k : ℕ+) :
    ∃ φ : (Finset.Icc (1 : ℕ+) k → G) → G,
      Measurable φ ∧ prodIic ξ k.1 = fun ω ↦ φ (fun i ↦ ξ i.1 ω) := by
  have : DiscreteMeasurableSpace G := MeasurableSingletonClass.toDiscreteMeasurableSpace
  obtain ⟨n, hn, hk⟩ : ∃ n : ℕ, ∃ hn : 1 ≤ n, k = ⟨n, hn⟩ :=
    ⟨k.1, k.2, PNat.eq rfl⟩
  subst hk
  induction n with
  | zero => exact absurd hn (by omega)
  | succ n ih =>
    rcases n with _ | n
    · refine ⟨fun f ↦ f ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩, Measurable.of_discrete, ?_⟩
      ext ω
      change 1 * ξ 1 ω = ξ 1 ω
      rw [one_mul]
    · obtain ⟨φ, -, hφ⟩ := ih (Nat.succ_pos n)
      let k₀ : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      let k₁ : ℕ+ := ⟨n + 2, Nat.succ_pos (n + 1)⟩
      have hk01 : k₀ ≤ k₁ := by change n + 1 ≤ n + 2; omega
      have hmem1 : k₁ ∈ Finset.Icc (1 : ℕ+) k₁ := Finset.mem_Icc.mpr ⟨k₁.2, le_rfl⟩
      let ψ : (Finset.Icc (1 : ℕ+) k₁ → G) → G := fun f ↦
        φ (fun i ↦ f ⟨i.1, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i.2).1,
          (Finset.mem_Icc.mp i.2).2.trans hk01⟩⟩) * f ⟨k₁, hmem1⟩
      refine ⟨ψ, Measurable.of_discrete, ?_⟩
      ext ω
      change prodIic ξ (n + 1) ω * ξ k₁ ω = ψ (fun i ↦ ξ i.1 ω)
      rw [hφ]

/-- For a multiplicative process $(X_m)_{m \ge 1}$ with $X_1 = \xi_1$ and
$X_{m+1} = X_m \xi_{m+1}$ over a finite group $G$, each $X_m$ is `AEMeasurable` whenever every
$\xi_k$ is `AEMeasurable`. -/
theorem aemeasurable_process [Finite G] (P : Measure Ω)
    {ξ X : ℕ+ → Ω → G} (hξ_meas : ∀ m : ℕ+, AEMeasurable (ξ m) P)
    (hX_one : X 1 = ξ 1) (hX_succ : ∀ m : ℕ+, X (m + 1) = X m * ξ (m + 1)) (m : ℕ+) :
    AEMeasurable (X m) P := by
  have : MeasurableMul₂ G := discrete_measurableMul₂
  obtain ⟨n, hn, hm⟩ : ∃ n : ℕ, ∃ hn : 1 ≤ n, m = ⟨n, hn⟩ := ⟨m.1, m.2, PNat.eq rfl⟩
  subst hm
  induction n with
  | zero => exact absurd hn (by omega)
  | succ n ih =>
    rcases n with _ | n
    · change AEMeasurable (X 1) P
      rw [hX_one]
      exact hξ_meas 1
    · have hprev := ih (Nat.succ_pos n)
      have hsucc : X ⟨n + 2, Nat.succ_pos (n + 1)⟩ =
          X ⟨n + 1, Nat.succ_pos n⟩ * ξ ⟨n + 2, Nat.succ_pos (n + 1)⟩ :=
        hX_succ ⟨n + 1, Nat.succ_pos n⟩
      rw [hsucc]
      exact hprev.mul (hξ_meas ⟨n + 2, Nat.succ_pos (n + 1)⟩)

/-- For an independent sequence $(\xi_m)_{m \ge 1}$ over a finite group $G$ and partial products
$X_1 = \xi_1$, $X_{m+1} = X_m \xi_{m+1}$, each $X_m$ is independent of the increment $\xi_{m+1}$.
-/
theorem indepFun_process_succ [Finite G] (P : Measure Ω)
    {ξ X : ℕ+ → Ω → G} (hξ_meas : ∀ m : ℕ+, AEMeasurable (ξ m) P)
    (hξ_indep : iIndepFun ξ P)
    (hX_one : X 1 = ξ 1) (hX_succ : ∀ m : ℕ+, X (m + 1) = X m * ξ (m + 1)) (m : ℕ+) :
    IndepFun (X m) (ξ (m + 1)) P := by
  have : DiscreteMeasurableSpace G := MeasurableSingletonClass.toDiscreteMeasurableSpace
  obtain ⟨φ, hφ_meas, hφ_eq⟩ := prodIic_factors_through ξ m
  have hX_eq : X m = φ ∘ fun ω (i : Finset.Icc (1 : ℕ+) m) ↦ ξ i.1 ω := by
    ext ω
    have hm_eq : m = ⟨m.1, m.2⟩ := PNat.eq rfl
    calc X m ω = X ⟨m.1, m.2⟩ ω := by rw [← hm_eq]
      _ = prodIic ξ m.1 ω := congrFun (prodIic_eq_process hX_one hX_succ m.1 m.2) ω
      _ = φ (fun i ↦ ξ i.1 ω) := congrFun hφ_eq ω
  have hdisj : Disjoint (Finset.Icc (1 : ℕ+) m) {m + 1} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
    intro h
    have hle : (m + 1 : ℕ) ≤ (m : ℕ) := h.2
    omega
  have hind_set : IndepFun (fun ω (i : Finset.Icc (1 : ℕ+) m) ↦ ξ i.1 ω)
      (fun ω (i : ({m + 1} : Finset ℕ+)) ↦ ξ i.1 ω) P :=
    hξ_indep.indepFun_finset₀ (Finset.Icc 1 m) {m + 1} hdisj hξ_meas
  have hcomp := hind_set.comp hφ_meas (measurable_pi_apply ⟨m + 1, Finset.mem_singleton_self _⟩)
  change IndepFun (φ ∘ fun ω (i : Finset.Icc (1 : ℕ+) m) ↦ ξ i.1 ω) (ξ (m + 1)) P at hcomp
  rwa [← hX_eq] at hcomp

/-- For an i.i.d. process $(X_m)_{m \ge 1}$ with $X_1 = \xi_1$ and $X_{m+1} = X_m \xi_{m+1}$, each
$X_m$ is `AEMeasurable`, independent of $\xi_{m+1}$, and satisfies
$\mathrm{Con}(X_m) = \mathrm{Con}(\xi_1)^m$. -/
theorem convMatrix_process_pow [Fintype G] [DecidableEq G] (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ X : ℕ+ → Ω → G} (hξ_meas : ∀ m : ℕ+, AEMeasurable (ξ m) P)
    (hξ_indep : iIndepFun ξ P) (hξ_ident : ∀ m : ℕ+, IdentDistrib (ξ m) (ξ 1) P P)
    (hX_one : X 1 = ξ 1) (hX_succ : ∀ m : ℕ+, X (m + 1) = X m * ξ (m + 1)) (m : ℕ+) :
    AEMeasurable (X m) P ∧ IndepFun (X m) (ξ (m + 1)) P ∧
      convMatrix P (X m) = (convMatrix P (ξ 1)) ^ (m : ℕ) := by
  have hX_meas : ∀ k : ℕ+, AEMeasurable (X k) P := aemeasurable_process P hξ_meas hX_one hX_succ
  have hX_indep : ∀ k : ℕ+, IndepFun (X k) (ξ (k + 1)) P :=
    indepFun_process_succ P hξ_meas hξ_indep hX_one hX_succ
  refine ⟨hX_meas m, hX_indep m, ?_⟩
  obtain ⟨n, hn, hm⟩ : ∃ n : ℕ, ∃ hn : 1 ≤ n, m = ⟨n, hn⟩ := ⟨m.1, m.2, PNat.eq rfl⟩
  subst hm
  induction n with
  | zero => exact absurd hn (by omega)
  | succ n ih =>
    rcases n with _ | n
    · change convMatrix P (X 1) = (convMatrix P (ξ 1)) ^ 1
      rw [hX_one, pow_one]
    · have ih' := ih (Nat.succ_pos n)
      have hsucc : X ⟨n + 2, Nat.succ_pos (n + 1)⟩ =
          X ⟨n + 1, Nat.succ_pos n⟩ * ξ (⟨n + 1, Nat.succ_pos n⟩ + 1) :=
        hX_succ ⟨n + 1, Nat.succ_pos n⟩
      have hpow : convMatrix P (X ⟨n + 2, Nat.succ_pos (n + 1)⟩) =
          convMatrix P (X ⟨n + 1, Nat.succ_pos n⟩) *
            convMatrix P (ξ (⟨n + 1, Nat.succ_pos n⟩ + 1)) := by
        rw [hsucc]
        exact convMatrix_mul_of_indepFun P (hX_meas _) (hξ_meas _) (hX_indep _)
      rw [hpow, ih', convMatrix_eq_of_identDistrib (hξ_ident (⟨n + 1, Nat.succ_pos n⟩ + 1))]
      simp only [PNat.mk_coe]
      exact (pow_succ (convMatrix P (ξ 1)) (n + 1)).symm

end MeasurableLaw

end ConvMatrix

end Papers.arxiv_2307_00332
