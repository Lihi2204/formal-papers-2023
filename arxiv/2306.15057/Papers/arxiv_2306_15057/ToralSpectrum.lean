module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Bunimovich, Yaofeng Su,
   "Estimates of constants in the limit theorems for chaotic dynamical systems",
   arXiv:2306.15057 (v1), https://arxiv.org/abs/2306.15057. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Dynamics.CatMap
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Bases
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Toral Automorphisms and Spectrum of Vempala's Coupled Cat-Map Family

This file formalizes under standard Lean axioms the hyperbolic toral automorphism geometry and
spectral analysis for Vempala's coupled cat-map family $f_d = A_d B_d A_d \in \mathrm{SL}(2d,
\mathbb{Z})$ acting on the $2d$-dimensional flat torus $\mathbb{T}^{2d} \cong \bigoplus_{i=1}^d
\mathbb{T}^2$.

## Main declarations

* `Papers.arxiv_2306_15057.blockFinEquiv`, `Papers.arxiv_2306_15057.torusBlockEquiv`:
  coordinate equivalence $\mathrm{Fin}\,d \times \mathrm{Fin}\,2 \simeq \mathrm{Fin}(2d)$ and
  topological group isomorphism $\mathbb{T}^{2d} \simeq_{\mathrm{t}+} \prod_{i=1}^d \mathbb{T}^2$.
* `Papers.arxiv_2306_15057.torusEndomorphism`, `Papers.arxiv_2306_15057.torusAutomorphism`,
  `Papers.arxiv_2306_15057.measurePreserving_torusAutomorphism`: endomorphisms and topological
  group automorphisms of `UnitAddTorus ι` induced by integer and special linear matrices, preserving
  the probability Haar `volume`.
* `Papers.arxiv_2306_15057.catBlockMatrix`, `Papers.arxiv_2306_15057.torusCatBlock`,
  `Papers.arxiv_2306_15057.torusCouplingBlock`, `Papers.arxiv_2306_15057.vempalaMatrix`,
  `Papers.arxiv_2306_15057.vempalaSL`, `Papers.arxiv_2306_15057.vempalaToralAuto`: the matrices
  $A_d$, $B_d$, and $f_d = A_d B_d A_d \in \mathrm{SL}(2d, \mathbb{Z})$, their symmetry and unit
  determinants, and the induced measure-preserving toral automorphism.
* `Papers.arxiv_2306_15057.charpoly_vempalaMatrix`,
  `Papers.arxiv_2306_15057.spectrum_vempalaMatrix`: exact characteristic polynomial and real
  spectrum of $f_d$ for all $d \ge 1$, proved via unitary block discrete Fourier diagonalization.
* `Papers.arxiv_2306_15057.vempalaMinUnstableEig`, `Papers.arxiv_2306_15057.vempalaTrueTheta`,
  `Papers.arxiv_2306_15057.vempalaUnstableLogDet`,
  `Papers.arxiv_2306_15057.vempalaTrueTheta_ne_paperTheta`: strict hyperbolicity, iterate
  nondegeneracy, unstable Jacobian log-determinant bounds, closed forms for $d \in \{1, 2, 3\}$,
  and proof that $\lambda_d^{-1} \ne (9 - \sqrt{77}) / 2$ for every $d \ge 1$.

## Source correspondence

* Section 4 (`template.tex`, lines 421–429) of `arXiv:2306.15057v1`: linear hyperbolic maps
  $f \in \mathrm{SL}(2d, \mathbb{Z})$ on $\mathbb{T}^{2d}$, block cat-map decomposition on
  $\bigoplus_{i=1}^d \mathbb{T}^2$, and Vempala's coupled example $f = A_d B_d A_d$.

## Formalization Notes

* In the Example of Section 4 (`template.tex`, line 428) of `arXiv:2306.15057v1`, after displaying
  the exact eigenvalue formula
  $[(9 + 6 \cos(2\pi j / d)) \pm \sqrt{(9 + 6 \cos(2\pi j / d))^2 - 4}] / 2$ ($j = 1, \dots, d$),
  the text writes $\theta = (9 - \sqrt{77}) / 2$ (evaluating at $\cos(2\pi j / d) = 0$). For
  $d = 1$, $\lambda_1^{-1} = (15 - \sqrt{221}) / 2 < (9 - \sqrt{77}) / 2$; for every $d \ge 2$,
  choosing $j = \lfloor d / 2 \rfloor \in \{1, \dots, d\}$ gives $\cos(2\pi j / d) \le -1 / 2 < 0$
  and hence $\lambda_d^{-1} > (9 - \sqrt{77}) / 2$ (for instance $\lambda_3^{-1} = 3 - 2\sqrt{2}$
  at $d = 3$). Thus $\lambda_d^{-1} \ne (9 - \sqrt{77}) / 2$ for all $d \ge 1$
  (`vempalaTrueTheta_ne_paperTheta`). Moreover, $\sum_{j=1}^d \ln \lambda_j \le d \ln((15 +
  \sqrt{221}) / 2)$ holds for all $d \ge 1$, with strict inequality whenever $d \ge 2$.
-/

public section

noncomputable section

open MeasureTheory Polynomial Matrix
open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2306_15057

/-! ### Part 1: Genuine $2d$-torus automorphisms and Haar measure preservation -/

/-- Block-index equivalence between `Fin d × Fin 2` and `Fin (2 * d)` sending `(i, b)` to
`2 * i + b`. -/
def blockFinEquiv (d : ℕ) : Fin d × Fin 2 ≃ Fin (2 * d) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv p := by ext <;> simp <;> omega
  right_inv k := by ext; simp; omega

/-- Underlying natural value of `blockFinEquiv d p`. -/
@[simp, grind =]
theorem blockFinEquiv_apply_val (d : ℕ) (p : Fin d × Fin 2) :
    (blockFinEquiv d p).1 = 2 * p.1.1 + p.2.1 := by rfl

/-- Underlying first component of `(blockFinEquiv d).symm k`. -/
@[simp, grind =]
theorem blockFinEquiv_symm_fst_val (d : ℕ) (k : Fin (2 * d)) :
    ((blockFinEquiv d).symm k).1.1 = k.1 / 2 := by rfl

/-- Underlying second component of `(blockFinEquiv d).symm k`. -/
@[simp, grind =]
theorem blockFinEquiv_symm_snd_val (d : ℕ) (k : Fin (2 * d)) :
    ((blockFinEquiv d).symm k).2.1 = k.1 % 2 := by rfl

/-- Topological additive group isomorphism identifying the $2d$-dimensional flat torus
`UnitAddTorus (Fin (2 * d))` with the $d$-fold product `Fin d → UnitAddTorus (Fin 2)` of
two-dimensional flat tori. -/
def torusBlockEquiv (d : ℕ) :
    UnitAddTorus (Fin (2 * d)) ≃ₜ+ (Fin d → UnitAddTorus (Fin 2)) where
  toFun z i b := z (blockFinEquiv d (i, b))
  invFun w k := w ((blockFinEquiv d).symm k).1 ((blockFinEquiv d).symm k).2
  left_inv z := by ext k; change z (blockFinEquiv d ((blockFinEquiv d).symm k)) = z k; simp
  right_inv w := by
    ext i b
    change w ((blockFinEquiv d).symm (blockFinEquiv d (i, b))).1
      ((blockFinEquiv d).symm (blockFinEquiv d (i, b))).2 = w i b; simp
  map_add' _ _ := rfl
  continuous_toFun := by
    change Continuous (fun (z : Fin (2 * d) → UnitAddCircle) (i : Fin d) (b : Fin 2) ↦
      z (blockFinEquiv d (i, b))); fun_prop
  continuous_invFun := by
    change Continuous (fun (w : Fin d → Fin 2 → UnitAddCircle) (k : Fin (2 * d)) ↦
      w ((blockFinEquiv d).symm k).1 ((blockFinEquiv d).symm k).2); fun_prop

/-- Explicit formula for `torusBlockEquiv`. -/
theorem torusBlockEquiv_def (d : ℕ) (z : UnitAddTorus (Fin (2 * d))) :
    torusBlockEquiv d z = fun i b ↦ z (blockFinEquiv d (i, b)) := by rfl

/-- Coordinatewise evaluation of `torusBlockEquiv`. -/
@[simp, grind =]
theorem torusBlockEquiv_apply (d : ℕ) (z : UnitAddTorus (Fin (2 * d))) (i : Fin d) (b : Fin 2) :
    torusBlockEquiv d z i b = z (blockFinEquiv d (i, b)) := by rfl

/-- Coordinatewise evaluation of `(torusBlockEquiv d).symm`. -/
@[simp, grind =]
theorem torusBlockEquiv_symm_apply (d : ℕ) (w : Fin d → UnitAddTorus (Fin 2)) (k : Fin (2 * d)) :
    (torusBlockEquiv d).symm w k =
      w ((blockFinEquiv d).symm k).1 ((blockFinEquiv d).symm k).2 := by rfl

private theorem measurePreserving_of_surjective_addMonoidHom
    {G H : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μG : Measure G) (μH : Measure H) [IsProbabilityMeasure μG] [IsProbabilityMeasure μH]
    [Measure.IsAddLeftInvariant μG] [Measure.IsAddLeftInvariant μH]
    (f : G →+ H) (hf : Measurable f) (hsurj : Function.Surjective f) :
    MeasurePreserving f μG μH := by
  refine ⟨hf, ?_⟩
  let ν : Measure H := Measure.addHaar
  have hmap_inv : Measure.IsAddLeftInvariant (Measure.map f μG) :=
    isAddLeftInvariant_map f.toAddHom hf hsurj
  have hmap_prob : IsProbabilityMeasure (Measure.map f μG) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h1 : Measure.map f μG = Measure.addHaarScalarFactor (Measure.map f μG) ν • ν :=
    Measure.isAddInvariant_eq_smul_of_compactSpace (Measure.map f μG) ν
  have h2 : μH = Measure.addHaarScalarFactor μH ν • ν :=
    Measure.isAddInvariant_eq_smul_of_compactSpace μH ν
  have hu1 : (Measure.map f μG) Set.univ = 1 := measure_univ
  have hu2 : μH Set.univ = 1 := measure_univ
  rw [h1] at hu1; rw [h2] at hu2
  simp only [FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hu1 hu2
  have hν0 : ν Set.univ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hu2; exact zero_ne_one hu2
  have hc : (Measure.addHaarScalarFactor (Measure.map f μG) ν : ENNReal) =
      (Measure.addHaarScalarFactor μH ν : ENNReal) :=
    (ENNReal.mul_left_inj hν0 (measure_ne_top ν Set.univ)).mp (hu1.trans hu2.symm)
  rw [h1, h2, ENNReal.coe_inj.mp hc]

private theorem isAddLeftInvariant_volume_unitAddTorus (ι : Type*) [Fintype ι] :
    Measure.IsAddLeftInvariant (volume : Measure (UnitAddTorus ι)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance

/-- The block isomorphism `torusBlockEquiv d` preserves the probability Haar `volume`. -/
theorem measurePreserving_torusBlockEquiv (d : ℕ) :
    MeasurePreserving (torusBlockEquiv d) volume volume := by
  let _ : Measure.IsAddLeftInvariant (volume : Measure (UnitAddTorus (Fin (2 * d)))) :=
    isAddLeftInvariant_volume_unitAddTorus (Fin (2 * d))
  let _ : ∀ _ : Fin d, Measure.IsAddLeftInvariant (volume : Measure (UnitAddTorus (Fin 2))) :=
    fun _ ↦ isAddLeftInvariant_volume_unitAddTorus (Fin 2)
  let _ : SecondCountableTopology (UnitAddTorus (Fin 2)) :=
    Topology.IsOpenQuotientMap.secondCountableTopology
      (TauCeti.UnitAddTorus.isOpenQuotientMap_coe (d := Fin 2))
  exact measurePreserving_of_surjective_addMonoidHom volume volume
    (torusBlockEquiv d).toAddMonoidHom (torusBlockEquiv d).continuous.measurable
    (torusBlockEquiv d).surjective

/-- Additive group endomorphism of the flat torus `UnitAddTorus ι` induced by an integer matrix
`M : Matrix ι ι ℤ` via `(torusEndomorphism M z) i = ∑ j, M i j • z j`. -/
def torusEndomorphism {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) :
    UnitAddTorus ι →+ UnitAddTorus ι where
  toFun z i := ∑ j, M i j • z j
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [smul_add, Finset.sum_add_distrib]

/-- Explicit function formula for `torusEndomorphism`. -/
theorem torusEndomorphism_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) (z : UnitAddTorus ι) :
    torusEndomorphism M z = fun i ↦ ∑ j, M i j • z j := by rfl

/-- Coordinatewise evaluation of `torusEndomorphism`. -/
@[simp, grind =]
theorem torusEndomorphism_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ)
    (z : UnitAddTorus ι) (i : ι) :
    torusEndomorphism M z i = ∑ j, M i j • z j := by rfl

/-- Every integer matrix induces a continuous endomorphism of `UnitAddTorus ι`. -/
theorem continuous_torusEndomorphism {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) :
    Continuous (torusEndomorphism M) := by
  change Continuous (fun (z : ι → UnitAddCircle) i ↦ ∑ j, M i j • z j); fun_prop

/-- Every integer matrix induces a measurable endomorphism of `UnitAddTorus ι`. -/
theorem measurable_torusEndomorphism {ι : Type*} [Fintype ι] (M : Matrix ι ι ℤ) :
    Measurable (torusEndomorphism M) := (continuous_torusEndomorphism M).measurable

/-- The zero matrix induces the trivial endomorphism of `UnitAddTorus ι`. -/
@[simp, grind =]
theorem torusEndomorphism_zero {ι : Type*} [Fintype ι] :
    torusEndomorphism (0 : Matrix ι ι ℤ) = 0 := by ext z i; simp

/-- The identity matrix induces the identity endomorphism of `UnitAddTorus ι`. -/
@[simp, grind =]
theorem torusEndomorphism_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    torusEndomorphism (1 : Matrix ι ι ℤ) = AddMonoidHom.id (UnitAddTorus ι) := by
  ext z i; simp [Matrix.one_apply]

/-- Matrix multiplication corresponds to composition of toral endomorphisms. -/
theorem torusEndomorphism_mul {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℤ) :
    torusEndomorphism (M * N) = (torusEndomorphism M).comp (torusEndomorphism N) := by
  ext z i
  simp only [torusEndomorphism_apply, Matrix.mul_apply, AddMonoidHom.comp_apply, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun k _ ↦ mul_smul (M i k) (N k j) (z j)

/-- Matrix powers correspond to iterates of the induced toral endomorphism. -/
theorem torusEndomorphism_iterate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (n : ℕ) :
    ⇑(torusEndomorphism (M ^ n)) = (⇑(torusEndomorphism M))^[n] := by
  induction n with
  | zero => rw [pow_zero, torusEndomorphism_one, Function.iterate_zero]; rfl
  | succ n ih =>
    rw [pow_succ', torusEndomorphism_mul, AddMonoidHom.coe_comp, ih, Function.iterate_succ']

/-- Topological additive group automorphism of `UnitAddTorus ι` induced by an element
`g : Matrix.SpecialLinearGroup ι ℤ`. -/
def torusAutomorphism {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.SpecialLinearGroup ι ℤ) : UnitAddTorus ι ≃ₜ+ UnitAddTorus ι where
  toFun := torusEndomorphism (g : Matrix ι ι ℤ)
  invFun := torusEndomorphism (↑g⁻¹ : Matrix ι ι ℤ)
  left_inv z := by
    change (torusEndomorphism (↑g⁻¹ : Matrix ι ι ℤ)).comp
      (torusEndomorphism (g : Matrix ι ι ℤ)) z = z
    rw [← torusEndomorphism_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, torusEndomorphism_one, AddMonoidHom.id_apply]
  right_inv z := by
    change (torusEndomorphism (g : Matrix ι ι ℤ)).comp
      (torusEndomorphism (↑g⁻¹ : Matrix ι ι ℤ)) z = z
    rw [← torusEndomorphism_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, torusEndomorphism_one, AddMonoidHom.id_apply]
  map_add' := (torusEndomorphism (g : Matrix ι ι ℤ)).map_add
  continuous_toFun := continuous_torusEndomorphism (g : Matrix ι ι ℤ)
  continuous_invFun := continuous_torusEndomorphism (↑g⁻¹ : Matrix ι ι ℤ)

/-- Underlying action of `torusAutomorphism`. -/
theorem torusAutomorphism_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.SpecialLinearGroup ι ℤ) (z : UnitAddTorus ι) :
    torusAutomorphism g z = torusEndomorphism (g : Matrix ι ι ℤ) z := by rfl

/-- Evaluation of `torusAutomorphism` in terms of `torusEndomorphism`. -/
@[simp, grind =]
theorem torusAutomorphism_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.SpecialLinearGroup ι ℤ) (z : UnitAddTorus ι) :
    torusAutomorphism g z = torusEndomorphism (g : Matrix ι ι ℤ) z := by rfl

/-- The inverse topological group automorphism corresponds to `g⁻¹`. -/
@[simp, grind =]
theorem torusAutomorphism_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.SpecialLinearGroup ι ℤ) :
    (torusAutomorphism g).symm = torusAutomorphism g⁻¹ := by ext z i; rfl

/-- The identity in `SL(ι, ℤ)` induces the identity automorphism of `UnitAddTorus ι`. -/
@[simp, grind =]
theorem torusAutomorphism_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    torusAutomorphism (1 : Matrix.SpecialLinearGroup ι ℤ) =
      ContinuousAddEquiv.refl (UnitAddTorus ι) := by ext z i; simp

/-- Iterates of `torusAutomorphism g` agree with `torusEndomorphism ((g : Matrix ι ι ℤ) ^ n)`. -/
theorem torusAutomorphism_iterate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.SpecialLinearGroup ι ℤ) (n : ℕ) :
    (⇑(torusAutomorphism g))^[n] = ⇑(torusEndomorphism ((g : Matrix ι ι ℤ) ^ n)) :=
  (torusEndomorphism_iterate (g : Matrix ι ι ℤ) n).symm

/-- Every special linear matrix `g : Matrix.SpecialLinearGroup ι ℤ` induces a `volume`-preserving
automorphism of the flat torus `UnitAddTorus ι`. -/
theorem measurePreserving_torusAutomorphism {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Matrix.SpecialLinearGroup ι ℤ) :
    MeasurePreserving (torusAutomorphism g) volume volume := by
  let _ : Measure.IsAddLeftInvariant (volume : Measure (UnitAddTorus ι)) :=
    isAddLeftInvariant_volume_unitAddTorus ι
  exact measurePreserving_of_surjective_addMonoidHom volume volume
    (torusAutomorphism g).toAddMonoidHom (torusAutomorphism g).continuous.measurable
    (torusAutomorphism g).surjective

/-! ### Part 2: Coupled cat-map matrices $A_d$, $B_d$, and $f_d = A_d B_d A_d$ -/

/-- Arnold's $2 \times 2$ cat-map block $\begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ defined
entrywise via `Matrix.of`. -/
def catBlockMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1

/-- Explicit definition of `catBlockMatrix`. -/
theorem catBlockMatrix_def :
    catBlockMatrix = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1 := by rfl

/-- Entrywise evaluation of `catBlockMatrix`. -/
@[simp, grind =]
theorem catBlockMatrix_apply (i j : Fin 2) :
    catBlockMatrix i j = if i = 0 ∧ j = 0 then 2 else 1 := by rfl

/-- `catBlockMatrix` coincides with `TauCeti.catMap`. -/
theorem catBlockMatrix_eq_catMap : catBlockMatrix = TauCeti.catMap := by
  rw [TauCeti.catMap_def]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `catBlockMatrix` is symmetric. -/
theorem isSymm_catBlockMatrix : catBlockMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [catBlockMatrix_apply]

/-- `catBlockMatrix` has determinant `1`. -/
@[simp, grind =]
theorem det_catBlockMatrix : catBlockMatrix.det = 1 := by
  rw [catBlockMatrix_eq_catMap]
  exact TauCeti.det_catMap

/-- `catBlockMatrix` has trace `3`. -/
@[simp, grind =]
theorem trace_catBlockMatrix : catBlockMatrix.trace = 3 := by
  rw [Matrix.trace_fin_two]
  simp [catBlockMatrix_apply]

/-- The block-diagonal cat-map matrix $A_d = \bigoplus_{i=1}^d \begin{pmatrix} 2 & 1 \\ 1 & 1
\end{pmatrix}$ on `Fin (2 * d)`. -/
def torusCatBlock (d : ℕ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℤ :=
  Matrix.of fun i j ↦
    if i.1 / 2 = j.1 / 2 then catBlockMatrix ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩ else 0

/-- Explicit definition of `torusCatBlock`. -/
theorem torusCatBlock_def (d : ℕ) :
    torusCatBlock d = Matrix.of fun i j ↦
      if i.1 / 2 = j.1 / 2 then catBlockMatrix ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩ else 0 := by
  rfl

/-- Entrywise evaluation of `torusCatBlock`. -/
@[simp, grind =]
theorem torusCatBlock_apply (d : ℕ) (i j : Fin (2 * d)) :
    torusCatBlock d i j =
      if i.1 / 2 = j.1 / 2 then catBlockMatrix ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩ else 0 := by
  rfl

private def swappedBlockEquiv (d : ℕ) : Fin 2 × Fin d ≃ Fin (2 * d) :=
  (Equiv.prodComm (Fin 2) (Fin d)).trans (blockFinEquiv d)

@[simp]
private theorem swappedBlockEquiv_apply_val (d : ℕ) (p : Fin 2 × Fin d) :
    (swappedBlockEquiv d p).1 = 2 * p.2.1 + p.1.1 := rfl

private theorem torusCatBlock_submatrix_swapped (d : ℕ) :
    (torusCatBlock d).submatrix (swappedBlockEquiv d) (swappedBlockEquiv d) =
      Matrix.blockDiagonal (fun _ : Fin d ↦ catBlockMatrix) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have ha : (2 * i.1 + a.1) / 2 = i.1 := by omega
  have hb : (2 * j.1 + b.1) / 2 = j.1 := by omega
  have ha' : (2 * i.1 + a.1) % 2 = a.1 := by omega
  have hb' : (2 * j.1 + b.1) % 2 = b.1 := by omega
  simp only [Matrix.submatrix_apply, torusCatBlock_apply, swappedBlockEquiv_apply_val,
    ha, hb, ha', hb', Fin.eta, Fin.val_inj, Matrix.blockDiagonal_apply]

/-- Under `torusBlockEquiv d`, the endomorphism `torusEndomorphism (torusCatBlock d)` acts
coordinatewise on each `UnitAddTorus (Fin 2)` factor as Arnold's cat map `TauCeti.catMap`. -/
theorem torusBlockEquiv_torusEndomorphism_torusCatBlock (d : ℕ)
    (z : UnitAddTorus (Fin (2 * d))) (i : Fin d) :
    torusBlockEquiv d (torusEndomorphism (torusCatBlock d) z) i =
      torusEndomorphism TauCeti.catMap (torusBlockEquiv d z i) := by
  ext a
  simp only [torusBlockEquiv_apply, torusEndomorphism_apply]
  rw [← Equiv.sum_comp (blockFinEquiv d), Fintype.sum_prod_type]
  have hblk (j : Fin d) (b : Fin 2) :
      torusCatBlock d (blockFinEquiv d (i, a)) (blockFinEquiv d (j, b)) =
        if i = j then TauCeti.catMap a b else 0 := by
    have hi : (2 * i.1 + a.1) / 2 = i.1 := by omega
    have hj : (2 * j.1 + b.1) / 2 = j.1 := by omega
    have ha : (2 * i.1 + a.1) % 2 = a.1 := by omega
    have hb : (2 * j.1 + b.1) % 2 = b.1 := by omega
    simp only [torusCatBlock_apply, blockFinEquiv_apply_val, hi, hj, ha, hb, Fin.eta, Fin.val_inj,
      catBlockMatrix_eq_catMap]
  simp_rw [hblk]
  have hsum (j : Fin d) :
      (∑ b : Fin 2, (if i = j then TauCeti.catMap a b else 0) • z (blockFinEquiv d (j, b))) =
        if i = j then ∑ b : Fin 2, TauCeti.catMap a b • z (blockFinEquiv d (j, b)) else 0 := by
    split_ifs <;> simp
  simp_rw [hsum]
  simp

/-- Conjugating `torusEndomorphism (torusCatBlock d)` by `torusBlockEquiv d` yields the $d$-fold
product of `torusEndomorphism TauCeti.catMap`. -/
theorem torusEndomorphism_torusCatBlock_conj (d : ℕ) (w : Fin d → UnitAddTorus (Fin 2)) :
    torusBlockEquiv d (torusEndomorphism (torusCatBlock d) ((torusBlockEquiv d).symm w)) =
      fun i ↦ torusEndomorphism TauCeti.catMap (w i) := by
  ext i a
  rw [torusBlockEquiv_torusEndomorphism_torusCatBlock, ContinuousAddEquiv.apply_symm_apply]

/-- The coupling block matrix
$B_d = \begin{pmatrix} 1 & \mathbf{0} & 1 \\ \mathbf{0} & A_{d-1} & \mathbf{0} \\
1 & \mathbf{0} & 2 \end{pmatrix}$ on `Fin (2 * d)`. -/
def torusCouplingBlock (d : ℕ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℤ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 0 ∧ j.1 = 2 * d - 1 then 1
    else if i.1 = 2 * d - 1 ∧ j.1 = 0 then 1 else if i.1 = 2 * d - 1 ∧ j.1 = 2 * d - 1 then 2
    else if h : (0 < i.1 ∧ i.1 < 2 * d - 1) ∧ (0 < j.1 ∧ j.1 < 2 * d - 1) then
      torusCatBlock (d - 1) ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0

/-- Explicit definition of `torusCouplingBlock`. -/
theorem torusCouplingBlock_def (d : ℕ) :
    torusCouplingBlock d = Matrix.of fun i j ↦
      if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 0 ∧ j.1 = 2 * d - 1 then 1
      else if i.1 = 2 * d - 1 ∧ j.1 = 0 then 1 else if i.1 = 2 * d - 1 ∧ j.1 = 2 * d - 1 then 2
      else if h : (0 < i.1 ∧ i.1 < 2 * d - 1) ∧ (0 < j.1 ∧ j.1 < 2 * d - 1) then
        torusCatBlock (d - 1) ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0 := by rfl

/-- Entrywise evaluation of `torusCouplingBlock`. -/
@[simp, grind =]
theorem torusCouplingBlock_apply (d : ℕ) (i j : Fin (2 * d)) :
    torusCouplingBlock d i j =
      if i.1 = 0 ∧ j.1 = 0 then 1 else if i.1 = 0 ∧ j.1 = 2 * d - 1 then 1
      else if i.1 = 2 * d - 1 ∧ j.1 = 0 then 1 else if i.1 = 2 * d - 1 ∧ j.1 = 2 * d - 1 then 2
      else if h : (0 < i.1 ∧ i.1 < 2 * d - 1) ∧ (0 < j.1 ∧ j.1 < 2 * d - 1) then
        torusCatBlock (d - 1) ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0 := by rfl

private def cyclicFinEquiv (d : ℕ) : Fin (2 * d) ≃ Fin (2 * d) where
  toFun k := if h : k.1 + 1 < 2 * d then ⟨k.1 + 1, h⟩ else ⟨0, by omega⟩
  invFun k := if h : k.1 = 0 then ⟨2 * d - 1, by omega⟩ else ⟨k.1 - 1, by omega⟩
  left_inv k := by
    have hk := k.2; ext
    by_cases h : k.1 + 1 < 2 * d; · simp [h]
    · simp [h]; omega
  right_inv k := by
    have hk := k.2; ext
    by_cases h : k.1 = 0
    · simp [h, show ¬ (2 * d - 1 + 1 < 2 * d) by omega]
    · simp [h, show k.1 - 1 + 1 < 2 * d by omega]; omega

private theorem cyclicFinEquiv_val {d : ℕ} (k : Fin (2 * d)) :
    (cyclicFinEquiv d k).1 = if k.1 + 1 < 2 * d then k.1 + 1 else 0 := by
  simp only [cyclicFinEquiv, Equiv.coe_fn_mk]; split_ifs <;> rfl

/-- Reindexing `torusCouplingBlock d` along the cyclic coordinate shift `k ↦ (k + 1) mod (2 * d)`
yields `torusCatBlock d`. -/
private theorem torusCouplingBlock_submatrix_cyclic (d : ℕ) :
    (torusCouplingBlock d).submatrix (cyclicFinEquiv d) (cyclicFinEquiv d) = torusCatBlock d := by
  ext i j
  have hi_lt := i.2; have hj_lt := j.2
  let i' := cyclicFinEquiv d i; let j' := cyclicFinEquiv d j
  have hi' : i'.1 = if i.1 + 1 < 2 * d then i.1 + 1 else 0 := cyclicFinEquiv_val i
  have hj' : j'.1 = if j.1 + 1 < 2 * d then j.1 + 1 else 0 := cyclicFinEquiv_val j
  change torusCouplingBlock d i' j' = torusCatBlock d i j
  rw [torusCouplingBlock_apply, torusCatBlock_apply]
  have htri_i : i.1 + 1 < 2 * d - 1 ∨ i.1 = 2 * d - 2 ∨ i.1 = 2 * d - 1 := by omega
  have htri_j : j.1 + 1 < 2 * d - 1 ∨ j.1 = 2 * d - 2 ∨ j.1 = 2 * d - 1 := by omega
  rcases htri_i with hiA | hiB | hiC <;> rcases htri_j with hjA | hjB | hjC
  · have hvi : i'.1 = i.1 + 1 := by simp [hi', show i.1 + 1 < 2 * d by omega]
    have hvj : j'.1 = j.1 + 1 := by simp [hj', show j.1 + 1 < 2 * d by omega]
    have hbnd : (0 < i'.1 ∧ i'.1 < 2 * d - 1) ∧ (0 < j'.1 ∧ j'.1 < 2 * d - 1) := by omega
    have hne1 : ¬ (i'.1 = 0 ∧ j'.1 = 0) := by omega
    have hne2 : ¬ (i'.1 = 0 ∧ j'.1 = 2 * d - 1) := by omega
    have hne3 : ¬ (i'.1 = 2 * d - 1 ∧ j'.1 = 0) := by omega
    have hne4 : ¬ (i'.1 = 2 * d - 1 ∧ j'.1 = 2 * d - 1) := by omega
    simp only [hne1, hne2, hne3, hne4, hbnd, ↓reduceIte, torusCatBlock_apply]
    simp only [and_self, ↓reduceDIte, hvi, hvj, add_tsub_cancel_right]
  · have hvi : i'.1 = i.1 + 1 := by simp [hi', show i.1 + 1 < 2 * d by omega]
    have hvj : j'.1 = 2 * d - 1 := by simp [hj', show j.1 + 1 < 2 * d by omega]; omega
    simp [hvi, hvj, show i.1 / 2 ≠ j.1 / 2 by omega, show i.1 + 1 ≠ 2 * d - 1 by omega]
  · have hvi : i'.1 = i.1 + 1 := by simp [hi', show i.1 + 1 < 2 * d by omega]
    have hvj : j'.1 = 0 := by simp [hj', show ¬ (j.1 + 1 < 2 * d) by omega]
    simp [hvi, hvj, show i.1 / 2 ≠ j.1 / 2 by omega, show i.1 + 1 ≠ 2 * d - 1 by omega]
  · have hvi : i'.1 = 2 * d - 1 := by simp [hi', show i.1 + 1 < 2 * d by omega]; omega
    have hvj : j'.1 = j.1 + 1 := by simp [hj', show j.1 + 1 < 2 * d by omega]
    simp [hvi, hvj, show i.1 / 2 ≠ j.1 / 2 by omega, show j.1 + 1 ≠ 2 * d - 1 by omega]
  · have hvi : i'.1 = 2 * d - 1 := by simp [hi', show i.1 + 1 < 2 * d by omega]; omega
    have hvj : j'.1 = 2 * d - 1 := by simp [hj', show j.1 + 1 < 2 * d by omega]; omega
    simp [hvi, hvj, show i.1 / 2 = j.1 / 2 by omega, show i.1 % 2 = 0 by omega,
      show j.1 % 2 = 0 by omega, show 2 * d - 1 ≠ 0 by omega, catBlockMatrix_apply]
  · have hvi : i'.1 = 2 * d - 1 := by simp [hi', show i.1 + 1 < 2 * d by omega]; omega
    have hvj : j'.1 = 0 := by simp [hj', show ¬ (j.1 + 1 < 2 * d) by omega]
    simp [hvi, hvj, show i.1 / 2 = j.1 / 2 by omega, show i.1 % 2 = 0 by omega,
      show j.1 % 2 = 1 by omega, show 2 * d - 1 ≠ 0 by omega, catBlockMatrix_apply]
  · have hvi : i'.1 = 0 := by simp [hi', show ¬ (i.1 + 1 < 2 * d) by omega]
    have hvj : j'.1 = j.1 + 1 := by simp [hj', show j.1 + 1 < 2 * d by omega]
    simp [hvi, hvj, show i.1 / 2 ≠ j.1 / 2 by omega, show j.1 + 1 ≠ 2 * d - 1 by omega]
  · have hvi : i'.1 = 0 := by simp [hi', show ¬ (i.1 + 1 < 2 * d) by omega]
    have hvj : j'.1 = 2 * d - 1 := by simp [hj', show j.1 + 1 < 2 * d by omega]; omega
    simp [hvi, hvj, show i.1 / 2 = j.1 / 2 by omega, show i.1 % 2 = 1 by omega,
      show j.1 % 2 = 0 by omega, show 2 * d - 1 ≠ 0 by omega, catBlockMatrix_apply]
  · have hvi : i'.1 = 0 := by simp [hi', show ¬ (i.1 + 1 < 2 * d) by omega]
    have hvj : j'.1 = 0 := by simp [hj', show ¬ (j.1 + 1 < 2 * d) by omega]
    simp [hvi, hvj, show i.1 / 2 = j.1 / 2 by omega, show i.1 % 2 = 1 by omega,
      show j.1 % 2 = 1 by omega, catBlockMatrix_apply]

/-- Vempala's coupled cat-map integer matrix $f_d = A_d B_d A_d$ on `Fin (2 * d)`. -/
def vempalaMatrix (d : ℕ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℤ :=
  torusCatBlock d * torusCouplingBlock d * torusCatBlock d

/-- Explicit product formula for `vempalaMatrix`. -/
theorem vempalaMatrix_def (d : ℕ) :
    vempalaMatrix d = torusCatBlock d * torusCouplingBlock d * torusCatBlock d := by rfl

/-- `torusCatBlock d` is symmetric for every `d : ℕ`. -/
theorem isSymm_torusCatBlock (d : ℕ) : (torusCatBlock d).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, torusCatBlock_apply]
  by_cases h : j.1 / 2 = i.1 / 2
  · simp only [h, ↓reduceIte]
    exact isSymm_catBlockMatrix.apply _ _
  · have h' : ¬ (i.1 / 2 = j.1 / 2) := fun heq ↦ h heq.symm
    simp [h, h']

/-- `torusCouplingBlock d` is symmetric for every `d : ℕ`. -/
theorem isSymm_torusCouplingBlock (d : ℕ) : (torusCouplingBlock d).IsSymm := by
  have hsub : torusCouplingBlock d =
      (torusCatBlock d).submatrix (cyclicFinEquiv d).symm (cyclicFinEquiv d).symm := by
    rw [← torusCouplingBlock_submatrix_cyclic d]; ext i j; simp
  rw [hsub]
  exact (isSymm_torusCatBlock d).submatrix _

/-- `vempalaMatrix d` is symmetric for every `d : ℕ`. -/
theorem isSymm_vempalaMatrix (d : ℕ) : (vempalaMatrix d).IsSymm := by
  rw [Matrix.IsSymm, vempalaMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_torusCatBlock d).eq, (isSymm_torusCouplingBlock d).eq, Matrix.mul_assoc]

/-- `torusCatBlock d` has determinant `1` for every `d : ℕ`. -/
@[simp, grind =]
theorem det_torusCatBlock (d : ℕ) : (torusCatBlock d).det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self (swappedBlockEquiv d), torusCatBlock_submatrix_swapped,
    Matrix.det_blockDiagonal]
  simp

/-- `torusCouplingBlock d` has determinant `1` for every `d : ℕ`. -/
@[simp, grind =]
theorem det_torusCouplingBlock (d : ℕ) : (torusCouplingBlock d).det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self (cyclicFinEquiv d), torusCouplingBlock_submatrix_cyclic,
    det_torusCatBlock]

/-- `vempalaMatrix d` has determinant `1` for every `d : ℕ`. -/
@[simp, grind =]
theorem det_vempalaMatrix (d : ℕ) : (vempalaMatrix d).det = 1 := by
  simp [vempalaMatrix_def]

/-- `vempalaMatrix d` packaged as an element of $\mathrm{SL}(2d, \mathbb{Z})$. -/
def vempalaSL (d : ℕ) : Matrix.SpecialLinearGroup (Fin (2 * d)) ℤ :=
  ⟨vempalaMatrix d, det_vempalaMatrix d⟩

/-- Explicit definition of `vempalaSL`. -/
theorem vempalaSL_def (d : ℕ) :
    vempalaSL d = ⟨vempalaMatrix d, det_vempalaMatrix d⟩ := by rfl

/-- Coercion of `vempalaSL d` to an integer matrix recovers `vempalaMatrix d`. -/
@[simp, grind =]
theorem coe_vempalaSL (d : ℕ) : (vempalaSL d : Matrix (Fin (2 * d)) (Fin (2 * d)) ℤ) =
    vempalaMatrix d := by rfl

/-- The topological group automorphism of the $2d$-torus `UnitAddTorus (Fin (2 * d))` induced by
`vempalaSL d`. -/
def vempalaToralAuto (d : ℕ) :
    UnitAddTorus (Fin (2 * d)) ≃ₜ+ UnitAddTorus (Fin (2 * d)) :=
  torusAutomorphism (vempalaSL d)

/-- Explicit definition of `vempalaToralAuto`. -/
theorem vempalaToralAuto_def (d : ℕ) :
    vempalaToralAuto d = torusAutomorphism (vempalaSL d) := by rfl

/-- Evaluation of `vempalaToralAuto d` via `torusEndomorphism (vempalaMatrix d)`. -/
@[simp, grind =]
theorem vempalaToralAuto_apply (d : ℕ) (z : UnitAddTorus (Fin (2 * d))) :
    vempalaToralAuto d z = torusEndomorphism (vempalaMatrix d) z := by rfl

/-- `vempalaToralAuto d` preserves the probability Haar `volume` on `UnitAddTorus (Fin (2 * d))`. -/
theorem measurePreserving_vempalaToralAuto (d : ℕ) :
    MeasurePreserving (vempalaToralAuto d) volume volume :=
  measurePreserving_torusAutomorphism (vempalaSL d)

/-! ### Part 3: Unitary block-DFT and exact characteristic polynomial & spectrum -/

/-- Modal trace parameter $9 + 6 \cos(2 \pi j / d)$ of the $j$-th $2 \times 2$ Fourier block of
`vempalaMatrix d`. -/
def vempalaTrace (d j : ℕ) : ℝ :=
  9 + 6 * Real.cos (2 * Real.pi * (j : ℝ) / (d : ℝ))

/-- Explicit formula for `vempalaTrace`. -/
theorem vempalaTrace_def (d j : ℕ) :
    vempalaTrace d j = 9 + 6 * Real.cos (2 * Real.pi * (j : ℝ) / (d : ℝ)) := by rfl

/-- Expanding eigenvalue $[(9 + 6 \cos(2\pi j / d)) + \sqrt{(9 + 6 \cos(2\pi j / d))^2 - 4}] / 2$
of the $j$-th $2 \times 2$ Fourier block of `vempalaMatrix d`. -/
def vempalaEigenvaluePlus (d j : ℕ) : ℝ :=
  (vempalaTrace d j + Real.sqrt (vempalaTrace d j ^ 2 - 4)) / 2

/-- Explicit formula for `vempalaEigenvaluePlus`. -/
theorem vempalaEigenvaluePlus_def (d j : ℕ) :
    vempalaEigenvaluePlus d j = (vempalaTrace d j + Real.sqrt (vempalaTrace d j ^ 2 - 4)) / 2 := by
  rfl

/-- Contracting eigenvalue $[(9 + 6 \cos(2\pi j / d)) - \sqrt{(9 + 6 \cos(2\pi j / d))^2 - 4}] / 2$
of the $j$-th $2 \times 2$ Fourier block of `vempalaMatrix d`. -/
def vempalaEigenvalueMinus (d j : ℕ) : ℝ :=
  (vempalaTrace d j - Real.sqrt (vempalaTrace d j ^ 2 - 4)) / 2

/-- Explicit formula for `vempalaEigenvalueMinus`. -/
theorem vempalaEigenvalueMinus_def (d j : ℕ) :
    vempalaEigenvalueMinus d j = (vempalaTrace d j - Real.sqrt (vempalaTrace d j ^ 2 - 4)) / 2 := by
  rfl

/-- At `j = 0`, `vempalaTrace d 0 = 15`. -/
@[simp, grind =]
theorem vempalaTrace_zero (d : ℕ) : vempalaTrace d 0 = 15 := by
  simp [vempalaTrace]; norm_num

/-- At `j = d` for `d ≥ 1`, `vempalaTrace d d = 15`. -/
@[simp, grind =]
theorem vempalaTrace_self {d : ℕ} (hd : 1 ≤ d) : vempalaTrace d d = 15 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [vempalaTrace, mul_div_cancel_right₀ _ hd0, Real.cos_two_pi]; norm_num

private def succMod (d : ℕ) (n : Fin d) : Fin d :=
  if h : n.1 + 1 < d then ⟨n.1 + 1, h⟩ else ⟨0, by omega⟩

private def predMod (d : ℕ) (m : Fin d) : Fin d :=
  if h : m.1 = 0 then ⟨d - 1, by omega⟩ else ⟨m.1 - 1, by omega⟩

private theorem succMod_predMod {d : ℕ} (m : Fin d) : succMod d (predMod d m) = m := by
  have hm := m.2; ext
  by_cases h0 : m.1 = 0
  · simp [predMod, succMod, h0, show ¬ (d - 1 + 1 < d) by omega]
  · simp [predMod, succMod, h0, show m.1 - 1 + 1 < d by omega]; omega

private theorem predMod_eq_iff {d : ℕ} (m n : Fin d) : predMod d m = n ↔ m = succMod d n := by
  have hn := n.2; constructor
  · rintro rfl; exact (succMod_predMod m).symm
  · rintro rfl; ext
    by_cases h : n.1 + 1 < d
    · simp [succMod, predMod, h]
    · simp [succMod, predMod, h]; omega

private theorem cyclicFinEquiv_symm_swapped_zero {d : ℕ} (m : Fin d) :
    (cyclicFinEquiv d).symm (swappedBlockEquiv d (0, m)) =
      swappedBlockEquiv d (1, predMod d m) := by
  have hm := m.2; ext
  by_cases h0 : m.1 = 0
  · simp [cyclicFinEquiv, swappedBlockEquiv_apply_val, predMod, h0]; omega
  · simp [cyclicFinEquiv, swappedBlockEquiv_apply_val, predMod, h0, show 2 * m.1 ≠ 0 by omega]
    omega

private theorem cyclicFinEquiv_symm_swapped_one {d : ℕ} (m : Fin d) :
    (cyclicFinEquiv d).symm (swappedBlockEquiv d (1, m)) =
      swappedBlockEquiv d (0, m) := by
  ext; simp [cyclicFinEquiv, swappedBlockEquiv_apply_val]

private theorem torusCouplingBlock_submatrix_swapped_apply {d : ℕ}
    (a b : Fin 2) (m n : Fin d) :
    (torusCouplingBlock d).submatrix (swappedBlockEquiv d) (swappedBlockEquiv d) (a, m) (b, n) =
      if a = 0 ∧ b = 0 then (if m = n then 1 else 0)
      else if a = 0 ∧ b = 1 then (if predMod d m = n then 1 else 0)
      else if a = 1 ∧ b = 0 then (if m = predMod d n then 1 else 0)
      else (if m = n then 2 else 0) := by
  have hB : torusCouplingBlock d =
      (torusCatBlock d).submatrix (cyclicFinEquiv d).symm (cyclicFinEquiv d).symm := by
    rw [← torusCouplingBlock_submatrix_cyclic d]; ext i j; simp
  have hcat := congr_fun₂ (torusCatBlock_submatrix_swapped d)
  fin_cases a <;> fin_cases b
  · change torusCouplingBlock d (swappedBlockEquiv d (0, m)) (swappedBlockEquiv d (0, n)) = _
    rw [hB, Matrix.submatrix_apply, cyclicFinEquiv_symm_swapped_zero,
      cyclicFinEquiv_symm_swapped_zero]
    have h := hcat (1, predMod d m) (1, predMod d n)
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, catBlockMatrix_apply] at h
    have hinj : (predMod d m = predMod d n) ↔ (m = n) := by rw [predMod_eq_iff, succMod_predMod]
    rw [h]; simp [hinj]
  · change torusCouplingBlock d (swappedBlockEquiv d (0, m)) (swappedBlockEquiv d (1, n)) = _
    rw [hB, Matrix.submatrix_apply, cyclicFinEquiv_symm_swapped_zero,
      cyclicFinEquiv_symm_swapped_one]
    have h := hcat (1, predMod d m) (0, n)
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, catBlockMatrix_apply] at h
    rw [h]; simp
  · change torusCouplingBlock d (swappedBlockEquiv d (1, m)) (swappedBlockEquiv d (0, n)) = _
    rw [hB, Matrix.submatrix_apply, cyclicFinEquiv_symm_swapped_one,
      cyclicFinEquiv_symm_swapped_zero]
    have h := hcat (0, m) (1, predMod d n)
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, catBlockMatrix_apply] at h
    rw [h]; simp
  · change torusCouplingBlock d (swappedBlockEquiv d (1, m)) (swappedBlockEquiv d (1, n)) = _
    rw [hB, Matrix.submatrix_apply, cyclicFinEquiv_symm_swapped_one,
      cyclicFinEquiv_symm_swapped_one]
    have h := hcat (0, m) (0, n)
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, catBlockMatrix_apply] at h
    rw [h]; simp

private def dftRoot (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

private theorem star_dftRoot_mul (d : ℕ) : star (dftRoot d) * dftRoot d = 1 := by
  have hconj : star (dftRoot d) = Complex.exp (-(2 * Real.pi * Complex.I / (d : ℂ))) := by
    rw [dftRoot, RCLike.star_def, ← Complex.exp_conj]; congr 1; simp [div_eq_mul_inv, map_ofNat]
  rw [hconj, dftRoot, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private theorem star_dftRoot_pow_mul (d k : ℕ) : star (dftRoot d ^ k) * dftRoot d ^ k = 1 := by
  rw [star_pow, ← mul_pow, star_dftRoot_mul, one_pow]

private theorem dftRoot_pow_self {d : ℕ} (hd : 1 ≤ d) : dftRoot d ^ d = 1 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dftRoot, ← Complex.exp_nat_mul]
  rw [show (d : ℂ) * (2 * ↑Real.pi * Complex.I / ↑d) = 2 * ↑Real.pi * Complex.I by field_simp,
    Complex.exp_two_pi_mul_I]

private theorem dftRoot_succMod_pow {d : ℕ} (hd : 1 ≤ d) (n j : Fin d) :
    dftRoot d ^ ((succMod d n).1 * j.1) = dftRoot d ^ (n.1 * j.1) * dftRoot d ^ j.1 := by
  have hn_lt := n.2; simp only [succMod]
  split_ifs with hn
  · rw [← pow_add]; congr 1; ring
  · have hpow : dftRoot d ^ (n.1 * j.1) * dftRoot d ^ j.1 = dftRoot d ^ (d * j.1) := by
      rw [← pow_add]; congr 1; nlinarith
    rw [show (⟨0, by omega⟩ : Fin d).1 * j.1 = 0 by simp, pow_zero, hpow, pow_mul,
      dftRoot_pow_self hd, one_pow]

private theorem dftRoot_predMod_pow {d : ℕ} (hd : 1 ≤ d) (m j : Fin d) :
    dftRoot d ^ ((predMod d m).1 * j.1) = dftRoot d ^ (m.1 * j.1) * star (dftRoot d ^ j.1) := by
  have hm := dftRoot_succMod_pow hd (predMod d m) j
  rw [succMod_predMod] at hm
  calc
    dftRoot d ^ ((predMod d m).1 * j.1)
        = (dftRoot d ^ ((predMod d m).1 * j.1) * dftRoot d ^ j.1) * star (dftRoot d ^ j.1) := by
          rw [mul_assoc, mul_comm (dftRoot d ^ j.1), star_dftRoot_pow_mul, mul_one]
    _ = dftRoot d ^ (m.1 * j.1) * star (dftRoot d ^ j.1) := by rw [hm]

private def scalarDFT (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun m j ↦ ((Real.sqrt d : ℝ) : ℂ)⁻¹ * dftRoot d ^ (m.1 * j.1)

private theorem conjTranspose_mul_scalarDFT {d : ℕ} (hd : 1 ≤ d) :
    (scalarDFT d)ᴴ * scalarDFT d = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, scalarDFT, Matrix.of_apply,
    Matrix.one_apply]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hnorm_inv : star (((Real.sqrt d : ℝ) : ℂ)⁻¹) * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [show star (((Real.sqrt d : ℝ) : ℂ)⁻¹) = ((Real.sqrt d : ℝ) : ℂ)⁻¹ by simp, ← mul_inv]
    congr 1; exact_mod_cast Real.mul_self_sqrt hd_pos.le
  let ζ : ℂ := star (dftRoot d ^ j.1) * dftRoot d ^ k.1
  have hterm (m : Fin d) :
      star (((Real.sqrt d : ℝ) : ℂ)⁻¹ * dftRoot d ^ (m.1 * j.1)) *
        (((Real.sqrt d : ℝ) : ℂ)⁻¹ * dftRoot d ^ (m.1 * k.1)) = (d : ℂ)⁻¹ * ζ ^ m.1 := by
    have hpow : star (dftRoot d ^ (m.1 * j.1)) * dftRoot d ^ (m.1 * k.1) = ζ ^ m.1 := by
      simp only [ζ, mul_pow, star_pow, ← pow_mul, mul_comm m.1]
    calc
      star (((Real.sqrt d : ℝ) : ℂ)⁻¹ * dftRoot d ^ (m.1 * j.1)) *
          (((Real.sqrt d : ℝ) : ℂ)⁻¹ * dftRoot d ^ (m.1 * k.1))
          = (star (((Real.sqrt d : ℝ) : ℂ)⁻¹) * ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
              (star (dftRoot d ^ (m.1 * j.1)) * dftRoot d ^ (m.1 * k.1)) := by rw [star_mul]; ring
      _ = (d : ℂ)⁻¹ * ζ ^ m.1 := by rw [hnorm_inv, hpow]
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hjk : j = k
  · subst hjk
    have hζ1 : ζ = 1 := star_dftRoot_pow_mul d j.1
    simp only [hζ1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ↓reduceIte]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  · simp only [hjk, ↓reduceIte, Fin.sum_univ_eq_sum_range (fun m ↦ ζ ^ m)]
    have hζd : ζ ^ d = 1 := by
      have h1 : (star (dftRoot d ^ j.1)) ^ d = 1 := by
        rw [← star_pow, ← pow_mul, mul_comm j.1 d, pow_mul, dftRoot_pow_self hd, one_pow, star_one]
      have h2 : (dftRoot d ^ k.1) ^ d = 1 := by
        rw [← pow_mul, mul_comm k.1 d, pow_mul, dftRoot_pow_self hd, one_pow]
      change (star (dftRoot d ^ j.1) * dftRoot d ^ k.1) ^ d = 1; rw [mul_pow, h1, h2, mul_one]
    have hζ_ne : ζ ≠ 1 := by
      have hexp : ζ = Complex.exp
          (((k.1 : ℝ) - (j.1 : ℝ)) / (d : ℝ) * (2 * Real.pi) * Complex.I) := by
        have hconj : star (dftRoot d ^ j.1) =
            Complex.exp (-(2 * Real.pi * (j.1 : ℂ) * Complex.I / (d : ℂ))) := by
          rw [dftRoot, ← Complex.exp_nat_mul, RCLike.star_def, ← Complex.exp_conj]
          congr 1; simp [div_eq_mul_inv, map_ofNat]; ring
        have hpos : dftRoot d ^ k.1 =
            Complex.exp (2 * Real.pi * (k.1 : ℂ) * Complex.I / (d : ℂ)) := by
          rw [dftRoot, ← Complex.exp_nat_mul]; congr 1; ring
        change star (dftRoot d ^ j.1) * dftRoot d ^ k.1 = _
        rw [hconj, hpos, ← Complex.exp_add]; congr 1; push_cast; ring
      intro h1; rw [hexp, Complex.exp_eq_one_iff] at h1; obtain ⟨n, hn⟩ := h1
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hn' : (((k.1 : ℝ) - (j.1 : ℝ)) / (d : ℝ) : ℂ) = (n : ℂ) :=
        mul_right_cancel₀ h2pi_ne (by simpa [mul_assoc] using hn)
      have hn_real : ((k.1 : ℝ) - (j.1 : ℝ)) / (d : ℝ) = (n : ℝ) := by exact_mod_cast hn'
      have hdiff_int : (k.1 : ℤ) - (j.1 : ℤ) = n * (d : ℤ) := by
        exact_mod_cast (div_eq_iff hd_pos.ne').mp hn_real
      have hj_lt : (j.1 : ℤ) < d := Nat.cast_lt.mpr j.2
      have hk_lt : (k.1 : ℤ) < d := Nat.cast_lt.mpr k.2
      have hn0 : n = 0 := by nlinarith
      subst hn0; apply hjk; ext; omega
    have hgeom : ∀ m : ℕ, (∑ i ∈ Finset.range m, ζ ^ i) * (ζ - 1) = ζ ^ m - 1 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
    have hsum0 : ∑ i ∈ Finset.range d, ζ ^ i = 0 :=
      mul_right_cancel₀ (sub_ne_zero.mpr hζ_ne) (by rw [hgeom d, hζd, sub_self, zero_mul])
    rw [hsum0, mul_zero]

/-- Unitary block-DFT matrix `U : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ`. -/
private def blockDFT (d : ℕ) : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then scalarDFT d p.2 q.2 else 0

private theorem conjTranspose_mul_blockDFT {d : ℕ} (hd : 1 ≤ d) :
    (blockDFT d)ᴴ * blockDFT d = 1 := by
  ext ⟨a, j⟩ ⟨b, k⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockDFT, Matrix.of_apply,
    Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    have hinner (c : Fin 2) :
        (∑ m : Fin d, star (if c = a then scalarDFT d m j else 0) *
          (if c = a then scalarDFT d m k else 0)) =
        if c = a then ((scalarDFT d)ᴴ * scalarDFT d) j k else 0 := by
      split_ifs <;> simp [Matrix.mul_apply]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ a]
    simp only [Finset.mem_univ, ↓reduceIte, conjTranspose_mul_scalarDFT hd, Matrix.one_apply]
    by_cases hjk : j = k <;> simp [hjk]
  · have hpne : (a, j) ≠ (b, k) := fun h ↦ hab (congrArg Prod.fst h)
    simp only [Matrix.one_apply, hpne, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hca : c = a
    · subst hca; simp [hab]
    · simp [hca]

private theorem blockDFT_mul_conjTranspose {d : ℕ} (hd : 1 ≤ d) :
    blockDFT d * (blockDFT d)ᴴ = 1 :=
  mul_eq_one_comm.mp (conjTranspose_mul_blockDFT hd)

private def modalCatBlock : Matrix (Fin 2) (Fin 2) ℂ :=
  catBlockMatrix.map (Int.castRingHom ℂ)

private def modalCouplingBlock (d : ℕ) (j : Fin d) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦
    if a = 0 ∧ b = 0 then 1
    else if a = 0 ∧ b = 1 then star (dftRoot d ^ j.1)
    else if a = 1 ∧ b = 0 then dftRoot d ^ j.1
    else 2

private def modalVempalaBlock (d : ℕ) (j : Fin d) : Matrix (Fin 2) (Fin 2) ℂ :=
  modalCatBlock * modalCouplingBlock d j * modalCatBlock

private theorem catBlockC_mul_blockDFT (d : ℕ) :
    Matrix.blockDiagonal (fun _ : Fin d ↦ modalCatBlock) * blockDFT d =
      blockDFT d * Matrix.blockDiagonal (fun _ : Fin d ↦ modalCatBlock) := by
  ext ⟨a, m⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, blockDFT,
    Matrix.of_apply]
  have hlhs (c : Fin 2) :
      (∑ n : Fin d, (if m = n then modalCatBlock a c else 0) *
        (if c = b then scalarDFT d n j else 0)) =
      if c = b then modalCatBlock a b * scalarDFT d m j else 0 := by
    by_cases hcb : c = b; · subst hcb; simp
    · simp [hcb]
  have hrhs (c : Fin 2) :
      (∑ k : Fin d, (if a = c then scalarDFT d m k else 0) *
        (if k = j then modalCatBlock c b else 0)) =
      if a = c then scalarDFT d m j * modalCatBlock a b else 0 := by
    by_cases hac : a = c; · subst hac; simp
    · simp [hac]
  simp_rw [hlhs, hrhs]; simp [mul_comm]

private theorem couplingBlockC_mul_blockDFT {d : ℕ} (hd : 1 ≤ d) :
    ((torusCouplingBlock d).submatrix (swappedBlockEquiv d) (swappedBlockEquiv d)).map
        (Int.castRingHom ℂ) * blockDFT d =
      blockDFT d * Matrix.blockDiagonal (modalCouplingBlock d) := by
  ext ⟨a, m⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.map_apply,
    torusCouplingBlock_submatrix_swapped_apply, blockDFT, Matrix.of_apply,
    Matrix.blockDiagonal_apply]
  have hrhs (c : Fin 2) :
      (∑ k : Fin d, (if a = c then scalarDFT d m k else 0) *
        (if k = j then modalCouplingBlock d k c b else 0)) =
      if a = c then scalarDFT d m j * modalCouplingBlock d j a b else 0 := by
    by_cases hac : a = c; · subst hac; simp
    · simp [hac]
  simp_rw [hrhs]; rw [Finset.sum_ite_eq Finset.univ a]; simp only [Finset.mem_univ, ↓reduceIte]
  have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
  · rw [Fin.sum_univ_two]; simp [modalCouplingBlock]
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, zero_ne_one, one_ne_zero, and_false, and_self, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, zero_add]
    have hterm (n : Fin d) :
        (Int.castRingHom ℂ) (if predMod d m = n then 1 else 0) * scalarDFT d n j =
          if predMod d m = n then scalarDFT d n j else 0 := by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_ite_eq Finset.univ (predMod d m)]
    simp only [Finset.mem_univ, ↓reduceIte, modalCouplingBlock, Matrix.of_apply, Fin.isValue,
      one_ne_zero, and_false, and_self, scalarDFT]
    rw [dftRoot_predMod_pow hd m j, mul_assoc]
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, one_ne_zero, false_and, and_self, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, add_zero]
    have hterm (n : Fin d) :
        (Int.castRingHom ℂ) (if m = predMod d n then 1 else 0) * scalarDFT d n j =
          if succMod d m = n then scalarDFT d n j else 0 := by
      by_cases hmn : succMod d m = n
      · subst hmn
        have hps : predMod d (succMod d m) = m := (predMod_eq_iff _ _).mpr rfl
        simp [hps]
      · have hmp : m ≠ predMod d n := fun h ↦ hmn ((predMod_eq_iff n m).mp h.symm).symm
        simp [hmn, hmp]
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_ite_eq Finset.univ (succMod d m)]
    simp only [Finset.mem_univ, ↓reduceIte, modalCouplingBlock, Matrix.of_apply, Fin.isValue,
      one_ne_zero, false_and, and_self, scalarDFT]
    rw [dftRoot_succMod_pow hd m j, mul_assoc]
  · rw [Fin.sum_univ_two]
    simp only [Fin.isValue, zero_ne_one, one_ne_zero, false_and, and_false, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, zero_add]
    have hterm (n : Fin d) :
        (Int.castRingHom ℂ) (if m = n then 2 else 0) * scalarDFT d n j =
          if m = n then 2 * scalarDFT d n j else 0 := by split_ifs <;> simp
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_ite_eq Finset.univ m]
    simp only [Finset.mem_univ, ↓reduceIte, modalCouplingBlock, Matrix.of_apply, Fin.isValue,
      one_ne_zero, false_and, and_false]
    ring

private theorem vempalaBlockC_mul_blockDFT {d : ℕ} (hd : 1 ≤ d) :
    ((vempalaMatrix d).submatrix (swappedBlockEquiv d) (swappedBlockEquiv d)).map
        (Int.castRingHom ℂ) * blockDFT d =
      blockDFT d * Matrix.blockDiagonal (modalVempalaBlock d) := by
  let e := swappedBlockEquiv d
  let AC := Matrix.blockDiagonal (fun _ : Fin d ↦ modalCatBlock)
  let BC := ((torusCouplingBlock d).submatrix e e).map (Int.castRingHom ℂ)
  have hsubA : ((torusCatBlock d).submatrix e e).map (Int.castRingHom ℂ) = AC := by
    rw [torusCatBlock_submatrix_swapped]
    ext ⟨a, i⟩ ⟨b, j⟩
    simp [AC, modalCatBlock, Matrix.blockDiagonal_apply]
  have hsubF : ((vempalaMatrix d).submatrix e e).map (Int.castRingHom ℂ) = AC * BC * AC := by
    rw [vempalaMatrix_def, ← Matrix.submatrix_mul_equiv _ _ _ e,
      ← Matrix.submatrix_mul_equiv _ _ _ e, ← RingHom.mapMatrix_apply, map_mul, map_mul]
    simp only [RingHom.mapMatrix_apply, hsubA, BC]
  rw [hsubF, Matrix.mul_assoc, Matrix.mul_assoc, catBlockC_mul_blockDFT,
    ← Matrix.mul_assoc BC, couplingBlockC_mul_blockDFT hd, Matrix.mul_assoc (blockDFT d),
    ← Matrix.mul_assoc AC, catBlockC_mul_blockDFT, Matrix.mul_assoc, ← Matrix.blockDiagonal_mul,
    ← Matrix.blockDiagonal_mul]
  congr 2; ext k : 1; simp [modalVempalaBlock, Matrix.mul_assoc]

private theorem det_modalVempalaBlock (d : ℕ) (j : Fin d) :
    (modalVempalaBlock d j).det = 1 := by
  have hA : modalCatBlock.det = 1 := by
    rw [modalCatBlock, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_catBlockMatrix, map_one]
  have hB : (modalCouplingBlock d j).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [modalCouplingBlock, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte,
      zero_ne_one, and_false, one_ne_zero, false_and]
    rw [star_dftRoot_pow_mul]; norm_num
  simp [modalVempalaBlock, hA, hB]

private theorem trace_modalVempalaBlock {d : ℕ} (j : Fin d) :
    (modalVempalaBlock d j).trace = (vempalaTrace d j.1 : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [modalVempalaBlock, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, modalCatBlock,
    Matrix.map_apply, catBlockMatrix_apply, modalCouplingBlock, Matrix.of_apply, and_self,
    ↓reduceIte, zero_ne_one, and_false, one_ne_zero, false_and, map_ofNat, map_one]
  have hsum : dftRoot d ^ j.1 + star (dftRoot d ^ j.1) =
      2 * (Real.cos (2 * Real.pi * (j.1 : ℝ) / (d : ℝ)) : ℂ) := by
    let θ : ℝ := 2 * Real.pi * (j.1 : ℝ) / (d : ℝ)
    have hpos : dftRoot d ^ j.1 = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [dftRoot, ← Complex.exp_nat_mul]; congr 1; simp only [θ]; push_cast; ring
    rw [hpos, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, RCLike.star_def,
      map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hlin :
      ((2 : ℂ) * 1 + 1 * dftRoot d ^ j.1) * 2 + (2 * star (dftRoot d ^ j.1) + 1 * 2) * 1 +
        ((1 * 1 + 1 * dftRoot d ^ j.1) * 1 + (1 * star (dftRoot d ^ j.1) + 1 * 2) * 1) =
        9 + 3 * (dftRoot d ^ j.1 + star (dftRoot d ^ j.1)) := by ring
  rw [hlin, hsum, vempalaTrace]; push_cast; ring

private theorem charpoly_blockDiagonal_eq {m o R : Type*} [Fintype m] [DecidableEq m]
    [Fintype o] [DecidableEq o] [CommRing R] (M : o → Matrix m m R) :
    (Matrix.blockDiagonal M).charpoly = ∏ i : o, (M i).charpoly := by
  have hcm : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal (fun i ↦ (M i).charmatrix) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hij : i = j
    · subst hij; by_cases hab : a = b <;> simp [Matrix.blockDiagonal_apply, hab]
    · simp [Matrix.blockDiagonal_apply, hij]
  rw [Matrix.charpoly, hcm, Matrix.det_blockDiagonal]; rfl

private theorem three_le_vempalaTrace (d j : ℕ) : 3 ≤ vempalaTrace d j := by
  linarith [Real.neg_one_le_cos (2 * Real.pi * (j : ℝ) / (d : ℝ)), vempalaTrace_def d j]

private theorem vempalaTrace_le_fifteen (d j : ℕ) : vempalaTrace d j ≤ 15 := by
  linarith [Real.cos_le_one (2 * Real.pi * (j : ℝ) / (d : ℝ)), vempalaTrace_def d j]

/-- Product of the expanding and contracting eigenvalues of each $2 \times 2$ Fourier block equals
`1`. -/
@[simp, grind =]
theorem vempalaEigenvaluePlus_mul_minus (d j : ℕ) :
    vempalaEigenvaluePlus d j * vempalaEigenvalueMinus d j = 1 := by
  have htr : 3 ≤ vempalaTrace d j := three_le_vempalaTrace d j
  have hsq : Real.sqrt (vempalaTrace d j ^ 2 - 4) ^ 2 = vempalaTrace d j ^ 2 - 4 :=
    Real.sq_sqrt (by nlinarith)
  rw [vempalaEigenvaluePlus, vempalaEigenvalueMinus]; nlinarith

/-- Sum of the expanding and contracting eigenvalues of each $2 \times 2$ Fourier block equals
`vempalaTrace d j`. -/
theorem vempalaEigenvaluePlus_add_minus (d j : ℕ) :
    vempalaEigenvaluePlus d j + vempalaEigenvalueMinus d j = vempalaTrace d j := by
  rw [vempalaEigenvaluePlus, vempalaEigenvalueMinus]; ring

private theorem prod_fin_eq_prod_Icc_of_zero_eq_self {M : Type*} [CommMonoid M] {d : ℕ}
    (hd : 1 ≤ d) (q : ℕ → M) (hq : q 0 = q d) :
    (∏ j : Fin d, q j.1) = ∏ j ∈ Finset.Icc 1 d, q j := by
  rw [Fin.prod_univ_eq_prod_range, ← Nat.Ico_zero_eq_range,
    ← Finset.insert_Ico_add_one_left_eq_Ico (by omega : 0 < d),
    Finset.prod_insert (by simp), hq, ← Finset.insert_right_Ico hd,
    Finset.prod_insert (by simp)]
  simp only [zero_add]

/-- Exact characteristic polynomial of `vempalaMatrix d` over `ℝ` for every `d ≥ 1`. -/
theorem charpoly_vempalaMatrix {d : ℕ} (hd : 1 ≤ d) :
    ((vempalaMatrix d).map (Int.castRingHom ℝ)).charpoly =
      ∏ j ∈ Finset.Icc 1 d,
        (X - C (vempalaEigenvaluePlus d j)) * (X - C (vempalaEigenvalueMinus d j)) := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  rw [← Matrix.charpoly_map]
  have hmap : ((vempalaMatrix d).map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) =
      (vempalaMatrix d).map (Int.castRingHom ℂ) := by ext i j; simp
  rw [hmap]
  let e := swappedBlockEquiv d
  let FC := ((vempalaMatrix d).submatrix e e).map (Int.castRingHom ℂ)
  have hsim1 : ((vempalaMatrix d).map (Int.castRingHom ℂ)).charpoly = FC.charpoly := by
    have heq : FC = ((vempalaMatrix d).map (Int.castRingHom ℂ)).reindex e.symm e.symm := by
      ext p q; simp [FC]
    rw [heq, Matrix.charpoly_reindex]
  have hsim2 : FC.charpoly = (Matrix.blockDiagonal (modalVempalaBlock d)).charpoly := by
    have hconj : (blockDFT d)ᴴ * FC * blockDFT d =
        Matrix.blockDiagonal (modalVempalaBlock d) := by
      rw [Matrix.mul_assoc, vempalaBlockC_mul_blockDFT hd, ← Matrix.mul_assoc,
        conjTranspose_mul_blockDFT hd, Matrix.one_mul]
    rw [← hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, blockDFT_mul_conjTranspose hd,
      Matrix.one_mul]
  rw [hsim1, hsim2, charpoly_blockDiagonal_eq]
  let qR : ℕ → ℝ[X] := fun k ↦
    (X - C (vempalaEigenvaluePlus d k)) * (X - C (vempalaEigenvalueMinus d k))
  have hblock (j : Fin d) :
      (modalVempalaBlock d j).charpoly = (qR j.1).map (algebraMap ℝ ℂ) := by
    rw [Matrix.charpoly_fin_two, trace_modalVempalaBlock, det_modalVempalaBlock]
    have hqR : qR j.1 = X ^ 2 - C (vempalaTrace d j.1) * X + 1 := by
      have hsum := vempalaEigenvaluePlus_add_minus d j.1
      have hprod := vempalaEigenvaluePlus_mul_minus d j.1
      calc
        qR j.1 = X ^ 2 - C (vempalaEigenvaluePlus d j.1 + vempalaEigenvalueMinus d j.1) * X +
            C (vempalaEigenvaluePlus d j.1 * vempalaEigenvalueMinus d j.1) := by
          simp only [qR, map_add, map_mul]; ring
        _ = X ^ 2 - C (vempalaTrace d j.1) * X + 1 := by rw [hsum, hprod, map_one]
    rw [hqR]; simp
  simp_rw [hblock]
  rw [Polynomial.map_prod]
  refine prod_fin_eq_prod_Icc_of_zero_eq_self hd (fun k ↦ (qR k).map (algebraMap ℝ ℂ)) ?_
  have htr0d : vempalaTrace d 0 = vempalaTrace d d := by
    rw [vempalaTrace_zero, vempalaTrace_self hd]
  simp only [qR, vempalaEigenvaluePlus, vempalaEigenvalueMinus, htr0d]

/-- Exact real spectrum of `vempalaMatrix d` for every `d ≥ 1`. -/
theorem spectrum_vempalaMatrix {d : ℕ} (hd : 1 ≤ d) :
    spectrum ℝ ((vempalaMatrix d).map (Int.castRingHom ℝ)) =
      ⋃ j ∈ Finset.Icc 1 d, {vempalaEigenvaluePlus d j, vempalaEigenvalueMinus d j} := by
  ext r
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_vempalaMatrix hd,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
    exists_prop]

/-! ### Part 4: Strict hyperbolicity, exact unstable invariants, and disproof for all $d \ge 1$ -/

private def quadPlus (t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 - 4)) / 2
private def quadMinus (t : ℝ) : ℝ := (t - Real.sqrt (t ^ 2 - 4)) / 2

private theorem quadPlus_three : quadPlus 3 = (3 + Real.sqrt 5) / 2 := by rw [quadPlus]; norm_num
private theorem quadMinus_three : quadMinus 3 = (3 - Real.sqrt 5) / 2 := by rw [quadMinus]; norm_num
private theorem quadMinus_nine : quadMinus 9 = (9 - Real.sqrt 77) / 2 := by rw [quadMinus]; norm_num
private theorem quadPlus_fifteen : quadPlus 15 = (15 + Real.sqrt 221) / 2 := by
  rw [quadPlus]; norm_num
private theorem quadMinus_fifteen : quadMinus 15 = (15 - Real.sqrt 221) / 2 := by
  rw [quadMinus]; norm_num

private theorem quadPlus_mul_quadMinus {t : ℝ} (ht : 2 ≤ t) : quadPlus t * quadMinus t = 1 := by
  have hsq : Real.sqrt (t ^ 2 - 4) ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  rw [quadPlus, quadMinus]; nlinarith

private theorem quadPlus_strictMono {s t : ℝ} (hs : 2 ≤ s) (hst : s < t) :
    quadPlus s < quadPlus t := by
  have hsqrt : Real.sqrt (s ^ 2 - 4) < Real.sqrt (t ^ 2 - 4) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  rw [quadPlus, quadPlus]; linarith

private theorem quadPlus_mono {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) : quadPlus s ≤ quadPlus t := by
  rcases hst.eq_or_lt with rfl | hlt; · exact le_rfl
  · exact (quadPlus_strictMono hs hlt).le

private theorem quadPlus_pos {t : ℝ} (ht : 2 ≤ t) : 0 < quadPlus t := by
  rw [quadPlus]; linarith [Real.sqrt_nonneg (t ^ 2 - 4)]

private theorem quadMinus_eq_inv {t : ℝ} (ht : 2 ≤ t) : quadMinus t = (quadPlus t)⁻¹ :=
  mul_left_cancel₀ (quadPlus_pos ht).ne'
    (by rw [quadPlus_mul_quadMinus ht, mul_inv_cancel₀ (quadPlus_pos ht).ne'])

private theorem quadMinus_strictAnti {s t : ℝ} (hs : 2 ≤ s) (hst : s < t) :
    quadMinus t < quadMinus s := by
  rw [quadMinus_eq_inv hs, quadMinus_eq_inv (hs.trans hst.le)]
  exact inv_strictAnti₀ (quadPlus_pos hs) (quadPlus_strictMono hs hst)

/-- Every modal trace `vempalaTrace d j` lies in the interval `[3, 15]`. -/
theorem vempalaTrace_bounds (d j : ℕ) : 3 ≤ vempalaTrace d j ∧ vempalaTrace d j ≤ 15 :=
  ⟨three_le_vempalaTrace d j, vempalaTrace_le_fifteen d j⟩

private theorem three_sub_sqrt_five_div_two_lt_one : (3 - Real.sqrt 5) / 2 < 1 := by
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private theorem one_lt_three_add_sqrt_five_div_two : 1 < (3 + Real.sqrt 5) / 2 := by
  linarith [Real.sqrt_nonneg 5]

/-- Uniform spectral gap and sharp bounds for `vempalaEigenvaluePlus d j` and
`vempalaEigenvalueMinus d j`. -/
theorem vempalaEigenvalue_bounds (d j : ℕ) :
    0 < vempalaEigenvalueMinus d j ∧
      vempalaEigenvalueMinus d j ≤ (3 - Real.sqrt 5) / 2 ∧
      (3 + Real.sqrt 5) / 2 ≤ vempalaEigenvaluePlus d j ∧
      vempalaEigenvaluePlus d j ≤ (15 + Real.sqrt 221) / 2 := by
  have htr3 : 3 ≤ vempalaTrace d j := three_le_vempalaTrace d j
  have htr15 : vempalaTrace d j ≤ 15 := vempalaTrace_le_fifteen d j
  have htr2 : 2 ≤ vempalaTrace d j := by linarith
  have hp_eq : vempalaEigenvaluePlus d j = quadPlus (vempalaTrace d j) := rfl
  have hm_eq : vempalaEigenvalueMinus d j = quadMinus (vempalaTrace d j) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm_eq, quadMinus_eq_inv htr2]; exact inv_pos.mpr (quadPlus_pos htr2)
  · rcases htr3.eq_or_lt with htr_eq | htr_lt
    · rw [hm_eq, ← htr_eq, quadMinus_three]
    · rw [hm_eq, ← quadMinus_three]; exact (quadMinus_strictAnti (by norm_num) htr_lt).le
  · rw [← quadPlus_three, hp_eq]; exact quadPlus_mono (by norm_num) htr3
  · rw [← quadPlus_fifteen, hp_eq]; exact quadPlus_mono htr2 htr15

/-- Strict hyperbolicity of `vempalaMatrix d`: no real eigenvalue has absolute value `1`. -/
theorem abs_ne_one_of_mem_spectrum_vempalaMatrix {d : ℕ} (hd : 1 ≤ d) {r : ℝ}
    (hr : r ∈ spectrum ℝ ((vempalaMatrix d).map (Int.castRingHom ℝ))) : |r| ≠ 1 := by
  rw [spectrum_vempalaMatrix hd, Set.mem_iUnion₂] at hr
  obtain ⟨j, _, rfl | rfl⟩ := hr
  · have h1 : 1 < vempalaEigenvaluePlus d j :=
      one_lt_three_add_sqrt_five_div_two.trans_le (vempalaEigenvalue_bounds d j).2.2.1
    rw [abs_of_pos (zero_lt_one.trans h1)]; exact h1.ne'
  · have hb := vempalaEigenvalue_bounds d j
    rw [abs_of_pos hb.1]; exact (hb.2.1.trans_lt three_sub_sqrt_five_div_two_lt_one).ne

/-- Every positive iterate of `vempalaMatrix d` has `det (1 - f_d ^ n) ≠ 0` (hyperbolic iterate
nondegeneracy / ergodicity criterion on the torus). -/
theorem det_one_sub_vempalaMatrix_pow_ne_zero {d n : ℕ} (hn : 1 ≤ n) :
    (1 - vempalaMatrix d ^ n).det ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : IsEmpty (Fin (2 * 0)) := by simp
    simp [Matrix.det_isEmpty]
  · have hd1 : 1 ≤ d := hd
    let e := swappedBlockEquiv d
    let FC := ((vempalaMatrix d).submatrix e e).map (Int.castRingHom ℂ)
    have hpow_conj : ∀ m : ℕ, FC ^ m * blockDFT d =
        blockDFT d * Matrix.blockDiagonal (fun j ↦ modalVempalaBlock d j ^ m) := fun m ↦ by
      induction m with
      | zero =>
        change 1 * blockDFT d = blockDFT d * Matrix.blockDiagonal 1
        rw [Matrix.one_mul, Matrix.blockDiagonal_one, Matrix.mul_one]
      | succ m ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc FC, vempalaBlockC_mul_blockDFT hd1,
          Matrix.mul_assoc, ← Matrix.blockDiagonal_mul]
        simp_rw [← pow_succ']
    have h1sub : (blockDFT d)ᴴ * (1 - FC ^ n) * blockDFT d =
        Matrix.blockDiagonal (fun j ↦ 1 - modalVempalaBlock d j ^ n) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, conjTranspose_mul_blockDFT hd1,
        Matrix.mul_assoc (blockDFT d)ᴴ, hpow_conj n, ← Matrix.mul_assoc,
        conjTranspose_mul_blockDFT hd1, Matrix.one_mul, ← Matrix.blockDiagonal_one,
        ← Matrix.blockDiagonal_sub]
      rfl
    have hdet_eq : ((1 - vempalaMatrix d ^ n).det : ℂ) =
        ∏ j : Fin d, (1 - modalVempalaBlock d j ^ n).det := by
      have hcast : ((1 - vempalaMatrix d ^ n).det : ℂ) =
          (((1 - vempalaMatrix d ^ n).submatrix e e).map (Int.castRingHom ℂ)).det := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_submatrix_equiv_self]; rfl
      have hpow_sub : ∀ m : ℕ, ((vempalaMatrix d ^ m).submatrix e e).map (Int.castRingHom ℂ) =
          FC ^ m := fun m ↦ by
        induction m with
        | zero => ext p q; simp [Matrix.one_apply]
        | succ m ih =>
          rw [pow_succ', ← Matrix.submatrix_mul_equiv _ _ _ e, ← RingHom.mapMatrix_apply, map_mul,
            RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ih, pow_succ']
      have hsub : (((1 - vempalaMatrix d ^ n).submatrix e e).map (Int.castRingHom ℂ)) =
          1 - FC ^ n := by
        rw [← RingHom.mapMatrix_apply]
        have h1e : ((1 - vempalaMatrix d ^ n).submatrix e e) =
            1 - (vempalaMatrix d ^ n).submatrix e e := by
          ext p q; simp [Matrix.one_apply]
        rw [h1e, map_sub, map_one, RingHom.mapMatrix_apply, hpow_sub n]
      have hdetU : (blockDFT d)ᴴ.det * (blockDFT d).det = 1 := by
        rw [← Matrix.det_mul, conjTranspose_mul_blockDFT hd1, Matrix.det_one]
      have hsim_det : ((blockDFT d)ᴴ * (1 - FC ^ n) * blockDFT d).det = (1 - FC ^ n).det := by
        rw [Matrix.det_mul, Matrix.det_mul]
        linear_combination (1 - FC ^ n).det * hdetU
      rw [hcast, hsub, ← hsim_det, h1sub, Matrix.det_blockDiagonal]
    intro hzero
    have hzeroC : ((1 - vempalaMatrix d ^ n).det : ℂ) = 0 := by exact_mod_cast hzero
    rw [hdet_eq, Finset.prod_eq_zero_iff] at hzeroC
    obtain ⟨j, _, hj0⟩ := hzeroC
    let Dj : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun b : Fin 2 ↦
        if b = 0 then vempalaEigenvaluePlus d j.1 else vempalaEigenvalueMinus d j.1)
    have hDj_det : Dj.det = 1 := by
      rw [Matrix.det_fin_two]; simp [Dj, vempalaEigenvaluePlus_mul_minus]
    have hDj_tr : Dj.trace = vempalaTrace d j.1 := by
      rw [Matrix.trace_fin_two]; simp [Dj, vempalaEigenvaluePlus_add_minus]
    have htr_pow : ∀ m : ℕ, (modalVempalaBlock d j ^ m).trace = ((Dj ^ m).trace : ℂ) := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        rcases m with _ | _ | k
        · simp
        · simp [trace_modalVempalaBlock, hDj_tr]
        · rw [Matrix.trace_pow_add_two_fin_two, Matrix.trace_pow_add_two_fin_two,
            trace_modalVempalaBlock, det_modalVempalaBlock, hDj_tr, hDj_det,
            ih (k + 1) (by omega), ih k (by omega)]
          push_cast; ring
    have h2lt : 2 < (Dj ^ n).trace :=
      Matrix.two_lt_trace_pow hDj_det (by linarith [three_le_vempalaTrace d j.1]) (by omega)
    rw [Matrix.det_one_sub_fin_two, det_pow, det_modalVempalaBlock, one_pow, htr_pow n] at hj0
    have hjR : (1 : ℝ) - (Dj ^ n).trace + 1 = 0 := by exact_mod_cast hj0
    linarith

/-- Minimum unstable eigenvalue $\lambda_d = \min_{1 \le j \le d} \lambda_+(d, j)$ of
`vempalaMatrix d` for `d ≥ 1`. -/
def vempalaMinUnstableEig (d : ℕ) (hd : 1 ≤ d) : ℝ :=
  (Finset.Icc 1 d).inf' (Finset.nonempty_Icc.mpr hd) (vempalaEigenvaluePlus d)

/-- Explicit definition of `vempalaMinUnstableEig`. -/
theorem vempalaMinUnstableEig_def (d : ℕ) (hd : 1 ≤ d) :
    vempalaMinUnstableEig d hd =
      (Finset.Icc 1 d).inf' (Finset.nonempty_Icc.mpr hd) (vempalaEigenvaluePlus d) := by rfl

/-- Reciprocal $\lambda_d^{-1} \in (0, 1)$ of the minimum unstable eigenvalue of `vempalaMatrix d`
for `d ≥ 1`. -/
def vempalaTrueTheta (d : ℕ) (hd : 1 ≤ d) : ℝ :=
  (vempalaMinUnstableEig d hd)⁻¹

/-- Explicit definition of `vempalaTrueTheta`. -/
theorem vempalaTrueTheta_def (d : ℕ) (hd : 1 ≤ d) :
    vempalaTrueTheta d hd = (vempalaMinUnstableEig d hd)⁻¹ := by rfl

/-- Unstable Jacobian log-determinant $\sum_{j=1}^d \ln \lambda_+(d, j)$ of `vempalaMatrix d`. -/
def vempalaUnstableLogDet (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 d, Real.log (vempalaEigenvaluePlus d j)

/-- Explicit definition of `vempalaUnstableLogDet`. -/
theorem vempalaUnstableLogDet_def (d : ℕ) :
    vempalaUnstableLogDet d = ∑ j ∈ Finset.Icc 1 d, Real.log (vempalaEigenvaluePlus d j) := by rfl

/-- For every `d ≥ 1`, `vempalaMinUnstableEig d hd ≥ (3 + √5) / 2 > 1`. -/
theorem three_add_sqrt_five_div_two_le_vempalaMinUnstableEig {d : ℕ} (hd : 1 ≤ d) :
    (3 + Real.sqrt 5) / 2 ≤ vempalaMinUnstableEig d hd := by
  rw [vempalaMinUnstableEig]
  exact Finset.le_inf' _ _ fun j _ ↦ (vempalaEigenvalue_bounds d j).2.2.1

/-- For every `d ≥ 1`, the true contraction parameter `vempalaTrueTheta d hd` lies in `(0, 1)`. -/
theorem vempalaTrueTheta_mem_Ioo {d : ℕ} (hd : 1 ≤ d) :
    vempalaTrueTheta d hd ∈ Set.Ioo 0 1 := by
  have h1 : 1 < vempalaMinUnstableEig d hd :=
    one_lt_three_add_sqrt_five_div_two.trans_le
      (three_add_sqrt_five_div_two_le_vempalaMinUnstableEig hd)
  rw [vempalaTrueTheta, Set.mem_Ioo]
  exact ⟨inv_pos.mpr (zero_lt_one.trans h1), inv_lt_one_of_one_lt₀ h1⟩

private theorem one_lt_vempalaEigenvaluePlus (d j : ℕ) : 1 < vempalaEigenvaluePlus d j :=
  one_lt_three_add_sqrt_five_div_two.trans_le (vempalaEigenvalue_bounds d j).2.2.1

/-- For every `d ≥ 1`, `1 ≤ vempalaUnstableLogDet d`. -/
theorem one_le_vempalaUnstableLogDet {d : ℕ} (hd : 1 ≤ d) : 1 ≤ vempalaUnstableLogDet d := by
  rw [vempalaUnstableLogDet]
  have hsingle : Real.log (vempalaEigenvaluePlus d d) ≤
      ∑ j ∈ Finset.Icc 1 d, Real.log (vempalaEigenvaluePlus d j) :=
    Finset.single_le_sum (fun j _ ↦ Real.log_nonneg (one_lt_vempalaEigenvaluePlus d j).le)
      (Finset.right_mem_Icc.mpr hd)
  have hdd : vempalaEigenvaluePlus d d = (15 + Real.sqrt 221) / 2 := by
    change quadPlus (vempalaTrace d d) = _; rw [vempalaTrace_self hd, quadPlus_fifteen]
  have hexp1 : Real.exp 1 ≤ (15 + Real.sqrt 221) / 2 := by
    have hmhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    have hhalf_le : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_le : Real.exp 1 ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2)]
    linarith [Real.sqrt_nonneg 221]
  rw [hdd] at hsingle
  exact ((Real.le_log_iff_exp_le (by positivity)).mpr hexp1).trans hsingle

/-- Because `1 ≤ vempalaUnstableLogDet d` for `d ≥ 1`, `max 1 (vempalaUnstableLogDet d)` simplifies
to `vempalaUnstableLogDet d`. -/
@[simp, grind =]
theorem max_one_vempalaUnstableLogDet {d : ℕ} (hd : 1 ≤ d) :
    max 1 (vempalaUnstableLogDet d) = vempalaUnstableLogDet d :=
  max_eq_right (one_le_vempalaUnstableLogDet hd)

/-- Upper bound `vempalaUnstableLogDet d ≤ d * log ((15 + √221) / 2)` for every `d ≥ 1`. -/
theorem vempalaUnstableLogDet_le {d : ℕ} (hd : 1 ≤ d) :
    vempalaUnstableLogDet d ≤ (d : ℝ) * Real.log ((15 + Real.sqrt 221) / 2) := by
  rw [vempalaUnstableLogDet]
  refine (Finset.sum_le_sum fun j _ ↦ Real.log_le_log
    (zero_lt_one.trans (one_lt_vempalaEigenvaluePlus d j)) (vempalaEigenvalue_bounds d j).2.2.2
    ).trans_eq ?_
  simp [Nat.card_Icc, show d + 1 - 1 = d by omega]

/-- For every `d ≥ 2`, `vempalaUnstableLogDet d` is strictly less than
`d * log ((15 + √221) / 2)`. -/
theorem vempalaUnstableLogDet_lt {d : ℕ} (hd : 2 ≤ d) :
    vempalaUnstableLogDet d < (d : ℝ) * Real.log ((15 + Real.sqrt 221) / 2) := by
  rw [vempalaUnstableLogDet]
  have hlt1 : Real.log (vempalaEigenvaluePlus d 1) < Real.log ((15 + Real.sqrt 221) / 2) := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    let α : ℝ := 2 * Real.pi / (d : ℝ)
    have hang_pos : 0 < α := by positivity
    have hang_le : α ≤ Real.pi := by
      simp only [α]; rw [div_le_iff₀ hd_pos]
      nlinarith [Real.pi_pos, (Nat.ofNat_le_cast.mpr hd : (2 : ℝ) ≤ d)]
    have hcos_lt : Real.cos α < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hang_pos.le, hang_le⟩ hang_pos
    have htr_lt : vempalaTrace d 1 < 15 := by
      rw [vempalaTrace, show 2 * Real.pi * ((1 : ℕ) : ℝ) / (d : ℝ) = α by simp [α]]; linarith
    have heig_lt : vempalaEigenvaluePlus d 1 < (15 + Real.sqrt 221) / 2 := by
      rw [← quadPlus_fifteen]
      exact quadPlus_strictMono (by linarith [three_le_vempalaTrace d 1]) htr_lt
    exact Real.log_lt_log (zero_lt_one.trans (one_lt_vempalaEigenvaluePlus d 1)) heig_lt
  refine (Finset.sum_lt_sum (fun j _ ↦ Real.log_le_log
    (zero_lt_one.trans (one_lt_vempalaEigenvaluePlus d j)) (vempalaEigenvalue_bounds d j).2.2.2)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hlt1⟩).trans_eq ?_
  simp [Nat.card_Icc, show d + 1 - 1 = d by omega]

/-- Exact formula for `vempalaTrueTheta` at `d = 1`. -/
theorem vempalaTrueTheta_one :
    vempalaTrueTheta 1 le_rfl = (15 - Real.sqrt 221) / 2 := by
  have hmin : vempalaMinUnstableEig 1 le_rfl = quadPlus 15 := by
    simp [vempalaMinUnstableEig, vempalaEigenvaluePlus, quadPlus]
  rw [vempalaTrueTheta, hmin, ← quadMinus_eq_inv (by norm_num), quadMinus_fifteen]

/-- Exact formula for `vempalaTrueTheta` at `d = 2`. -/
theorem vempalaTrueTheta_two :
    vempalaTrueTheta 2 (by decide) = (3 - Real.sqrt 5) / 2 := by
  have htr1 : vempalaTrace 2 1 = 3 := by
    have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
    rw [vempalaTrace, harg, Real.cos_pi]; norm_num
  have hp1 : vempalaEigenvaluePlus 2 1 = (3 + Real.sqrt 5) / 2 := by
    rw [vempalaEigenvaluePlus, htr1]; norm_num
  have hmin : vempalaMinUnstableEig 2 (by decide) = (3 + Real.sqrt 5) / 2 := by
    apply le_antisymm
    · rw [← hp1, vempalaMinUnstableEig]; exact Finset.inf'_le _ (by decide)
    · exact three_add_sqrt_five_div_two_le_vempalaMinUnstableEig (by decide)
  rw [vempalaTrueTheta, hmin, ← quadPlus_three, ← quadMinus_eq_inv (by norm_num), quadMinus_three]

private theorem quadPlus_six : quadPlus 6 = 3 + 2 * Real.sqrt 2 := by
  have hsqrt : Real.sqrt (6 ^ 2 - 4 : ℝ) = 4 * Real.sqrt 2 := by
    have hsq : (4 * Real.sqrt 2) ^ 2 = (6 ^ 2 - 4 : ℝ) := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  rw [quadPlus, hsqrt]; ring

private theorem vempalaEigenvaluePlus_three_one :
    vempalaEigenvaluePlus 3 1 = 3 + 2 * Real.sqrt 2 := by
  have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
    push_cast; ring
  have htr : vempalaTrace 3 1 = 6 := by
    rw [vempalaTrace, harg, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  change quadPlus (vempalaTrace 3 1) = _; rw [htr, quadPlus_six]

private theorem vempalaEigenvaluePlus_three_two :
    vempalaEigenvaluePlus 3 2 = 3 + 2 * Real.sqrt 2 := by
  have harg : 2 * Real.pi * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi / 3 + Real.pi := by
    push_cast; ring
  have htr : vempalaTrace 3 2 = 6 := by
    rw [vempalaTrace, harg, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  change quadPlus (vempalaTrace 3 2) = _; rw [htr, quadPlus_six]

/-- Exact formula for `vempalaTrueTheta` at `d = 3`. -/
theorem vempalaTrueTheta_three :
    vempalaTrueTheta 3 (by decide) = 3 - 2 * Real.sqrt 2 := by
  have hp3 : vempalaEigenvaluePlus 3 3 = (15 + Real.sqrt 221) / 2 := by
    change quadPlus (vempalaTrace 3 3) = _; rw [vempalaTrace_self (by decide), quadPlus_fifteen]
  have hle3 : 3 + 2 * Real.sqrt 2 ≤ (15 + Real.sqrt 221) / 2 := by
    rw [← quadPlus_six, ← quadPlus_fifteen]; exact quadPlus_mono (by norm_num) (by norm_num)
  have hmin : vempalaMinUnstableEig 3 (by decide) = 3 + 2 * Real.sqrt 2 := by
    apply le_antisymm
    · rw [← vempalaEigenvaluePlus_three_one, vempalaMinUnstableEig]
      exact Finset.inf'_le _ (by decide)
    · rw [vempalaMinUnstableEig]
      refine Finset.le_inf' _ _ fun j hj ↦ ?_
      rcases (show j = 1 ∨ j = 2 ∨ j = 3 by rw [Finset.mem_Icc] at hj; omega) with rfl | rfl | rfl
      · exact vempalaEigenvaluePlus_three_one.ge
      · exact vempalaEigenvaluePlus_three_two.ge
      · exact hle3.trans hp3.symm.le
  have hpos : 0 < 3 + 2 * Real.sqrt 2 := by positivity
  rw [vempalaTrueTheta, hmin]
  exact mul_left_cancel₀ hpos.ne'
    (by rw [mul_inv_cancel₀ hpos.ne']; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])

/-- Exact formula for `vempalaUnstableLogDet` at `d = 3`. -/
theorem vempalaUnstableLogDet_three :
    vempalaUnstableLogDet 3 =
      Real.log ((15 + Real.sqrt 221) / 2) + 2 * Real.log (3 + 2 * Real.sqrt 2) := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hp3 : vempalaEigenvaluePlus 3 3 = (15 + Real.sqrt 221) / 2 := by
    change quadPlus (vempalaTrace 3 3) = _; rw [vempalaTrace_self (by decide), quadPlus_fifteen]
  rw [vempalaUnstableLogDet, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    vempalaEigenvaluePlus_three_one, vempalaEigenvaluePlus_three_two, hp3]
  ring

/-- For every `d ≥ 2`, `vempalaTrueTheta d hd` is strictly larger than `(9 - √77) / 2`. -/
theorem paperTheta_lt_vempalaTrueTheta {d : ℕ} (hd : 2 ≤ d) :
    (9 - Real.sqrt 77) / 2 < vempalaTrueTheta d (by omega) := by
  let k : ℕ := d / 2
  have hk_mem : k ∈ Finset.Icc 1 d := by simp only [Finset.mem_Icc, k]; omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := 2 * Real.pi * (k : ℝ) / (d : ℝ)
  have hθ_gt : Real.pi / 2 < θ := by
    have hk_real : (d : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show d ≤ 3 * k by simp [k]; omega)
    have hge : 2 * Real.pi / 3 ≤ θ := by
      simp only [θ]; rw [div_le_div_iff₀ (by norm_num) hd_pos]; nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  have hθ_le : θ ≤ Real.pi := by
    have hk_real : 2 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 * k ≤ d by simp [k]; omega)
    simp only [θ]; rw [div_le_iff₀ hd_pos]; nlinarith [Real.pi_pos]
  have hcos_neg : Real.cos θ < 0 := by
    rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hθ_le⟩ hθ_gt
  have htr_lt : vempalaTrace d k < 9 := by rw [vempalaTrace]; linarith
  have hmin_le : vempalaMinUnstableEig d (by omega) ≤ vempalaEigenvaluePlus d k :=
    Finset.inf'_le _ hk_mem
  have heig_lt : vempalaEigenvaluePlus d k < quadPlus 9 :=
    quadPlus_strictMono (by linarith [three_le_vempalaTrace d k]) htr_lt
  have hmin_pos : 0 < vempalaMinUnstableEig d (by omega) :=
    zero_lt_one.trans (one_lt_three_add_sqrt_five_div_two.trans_le
      (three_add_sqrt_five_div_two_le_vempalaMinUnstableEig (by omega)))
  rw [← quadMinus_nine, quadMinus_eq_inv (by norm_num), vempalaTrueTheta]
  exact inv_strictAnti₀ hmin_pos (hmin_le.trans_lt heig_lt)

/-- For **every** `d ≥ 1`, the true contraction parameter `vempalaTrueTheta d hd = λ_d⁻¹` of
Vempala's coupled cat-map matrix `vempalaMatrix d` differs from `(9 - √77) / 2`. -/
theorem vempalaTrueTheta_ne_paperTheta {d : ℕ} (hd : 1 ≤ d) :
    vempalaTrueTheta d hd ≠ (9 - Real.sqrt 77) / 2 := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [vempalaTrueTheta_one, ← quadMinus_fifteen, ← quadMinus_nine]
    exact (quadMinus_strictAnti (by norm_num) (by norm_num)).ne
  · exact (paperTheta_lt_vempalaTrueTheta hd2).ne'

end Papers.arxiv_2306_15057
