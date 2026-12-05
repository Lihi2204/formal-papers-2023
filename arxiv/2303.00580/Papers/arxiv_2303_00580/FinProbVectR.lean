module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Zaccaria, "The propagation game:
   on simulatability, correlation matrices, and probing security", arXiv:2303.00580,
   https://arxiv.org/abs/2303.00580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00580.FinProbVect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The `FinProbVect_R` PROP Category, Random Gate, and the Cut Rule

This module formalizes Section 3.2 (`main.tex:384-418`) of Vittorio Zaccaria,
*The propagation game: on simulatability, correlation matrices, and probing security*
(`arXiv:2303.00580`).

## Main definitions

* `Papers.arxiv_2303_00580.randomizedKernel`, `randomizedCorrMatrix`: Markov kernel and
  correlation matrix of a randomized Boolean circuit `(r, f)`.
* `Papers.arxiv_2303_00580.FinProbVectR`: the symmetric monoidal PROP category of randomized
  circuit correlation matrices (`Category`, `MonoidalCategory`, `SymmetricCategory`).
* `finProbVectToR : FinProbVect ⥤ FinProbVectR` and
  `finProbVectRToFGModule : FinProbVectR ⥤ FGModuleCat ℝ`: faithful embeddings.
* `randomGate : (⟨0⟩ : FinProbVectR) ⟶ ⟨1⟩`: the uniform random bit generator
  $\ket{0} = W_!^\intercal$.

## Main results

* `randomizedCorrMatrix_apply_eq_corrMatrix`: closed-form entry identity
  $(W_{(r,f)})_{\omega,\alpha} = (W_f)_{\omega,(\alpha, 0)}$.
* `randomGate_mat`, `randomGate_eq_eraseGate_transpose`: $\ket{0} = [1, 0]^\intercal = !^\dagger$
  (`main.tex:386`).
* `cut_rule_left`, `cut_rule_right`: the cut rule $W_\oplus (\ket{0} \otimes I) = \ket{0}\bra{0}$
  (`main.tex:391-402`).
* `and_random_mat`, `and_cut_rule_ne`: $W_\wedge (\ket{0} \otimes I) =
  \begin{bmatrix} 1 & 0 \\ 1/2 & 1/2 \end{bmatrix} \neq \ket{0}\bra{0}$ (`main.tex:406-417`).
-/

public section

namespace Papers.arxiv_2303_00580

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
  Cslib Cslib.BitString Cslib.Probability.PMF Finset Matrix
open scoped BigOperators

/-! ### Randomized Boolean circuits and correlation matrices -/

/-- Markov kernel of a randomized Boolean circuit with `r` uniform random bits feeding into
a deterministic Boolean function `f : BitString (n + r) → BitString m`. -/
noncomputable def randomizedKernel {n m : ℕ} (r : ℕ) (f : BitString (n + r) → BitString m) :
    BitString n → PMF (BitString m) :=
  fun x ↦ (uniformOfFintype (BitString r)).map fun ρ ↦ f (bitAppend x ρ)

theorem randomizedKernel_apply {n m : ℕ} (r : ℕ) (f : BitString (n + r) → BitString m)
    (x : BitString n) :
    randomizedKernel r f x = (uniformOfFintype (BitString r)).map fun ρ ↦ f (bitAppend x ρ) := by
  rfl

/-- Correlation matrix of a randomized Boolean circuit `(r, f)`. -/
noncomputable def randomizedCorrMatrix {n m : ℕ} (r : ℕ) (f : BitString (n + r) → BitString m) :
    Matrix (BitString m) (BitString n) ℝ :=
  kernelCorrMatrix (randomizedKernel r f)

/-- Closed-form entry formula: the correlation matrix of `(r, f)` is the $\beta = 0$ column slice
of $W_f$, i.e. $(W_f)_{\omega, (\alpha, 0)}$. -/
theorem randomizedCorrMatrix_apply_eq_corrMatrix {n m : ℕ} (r : ℕ)
    (f : BitString (n + r) → BitString m) (ω : BitString m) (α : BitString n) :
    randomizedCorrMatrix r f ω α = corrMatrix f ω (bitAppend α 0) := by
  rw [randomizedCorrMatrix, kernelCorrMatrix_apply, corrMatrix_apply]
  have hrow : ∀ x : BitString n,
      walshFourier (pmfToReal (randomizedKernel r f x)) ω =
        (2 : ℝ)⁻¹ ^ r * ∑ ρ : BitString r, parityChar ω (f (bitAppend x ρ)) := by
    intro x
    rw [randomizedKernel, pmfToReal_map, ← corrMatrix_mulVec_walshFourier]
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [walshFourier_uniform]
    rw [Finset.sum_eq_single (0 : BitString r)]
    · simp only [ite_true, mul_one, corrMatrix_apply, parityChar_zero_left, mul_one]
    · intro β _ hβ
      simp [hβ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hrow]
  have hsum :
      ∑ z : BitString (n + r), parityChar ω (f z) * parityChar (bitAppend α 0) z =
        ∑ x : BitString n,
          (∑ ρ : BitString r, parityChar ω (f (bitAppend x ρ))) * parityChar α x := by
    rw [Fintype.sum_equiv (bitSplitEquiv n r) _ (fun p ↦
        parityChar ω (f (bitAppend p.1 p.2)) * parityChar α p.1)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]
    · intro z
      simp only [bitSplitEquiv_apply, bitAppend_bitLeft_bitRight]
      conv_lhs => rw [← bitAppend_bitLeft_bitRight z, parityChar_bitAppend]
      rw [parityChar_zero_left, mul_one, bitAppend_bitLeft_bitRight]
  rw [hsum, pow_add]
  have hpull :
      ∑ x : BitString n,
        ((2 : ℝ)⁻¹ ^ r * ∑ ρ : BitString r, parityChar ω (f (bitAppend x ρ))) * parityChar α x =
      (2 : ℝ)⁻¹ ^ r * ∑ x : BitString n,
        (∑ ρ : BitString r, parityChar ω (f (bitAppend x ρ))) * parityChar α x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hpull]
  ring

/-! ### The `FinProbVectR` PROP category (§3.2) -/

/-- Objects of the PROP category `FinProbVect_R`: natural numbers representing wire counts
(`main.tex:388`). -/
@[ext]
structure FinProbVectR where
  /-- Number of bit-wires. -/
  wires : ℕ
  deriving DecidableEq, Inhabited

/-- Morphisms in `FinProbVect_R`: correlation matrices of randomized Boolean circuits
(`main.tex:388`). -/
@[ext]
structure FinProbVectR.Hom (X Y : FinProbVectR) where
  /-- Underlying $2^m \times 2^n$ correlation matrix. -/
  mat : Matrix (BitString Y.wires) (BitString X.wires) ℝ
  /-- Witness that `mat` is realized by a randomized Boolean circuit `(r, f)`. -/
  exists_circuit :
    ∃ (r : ℕ) (f : BitString (X.wires + r) → BitString Y.wires),
      mat = randomizedCorrMatrix r f

/-- Construct a `FinProbVectR` morphism from a randomized circuit `(r, f)`. -/
noncomputable def FinProbVectR.ofCircuit {n m : ℕ} (r : ℕ)
    (f : BitString (n + r) → BitString m) : FinProbVectR.Hom ⟨n⟩ ⟨m⟩ where
  mat := randomizedCorrMatrix r f
  exists_circuit := ⟨r, f, rfl⟩

theorem FinProbVectR.ofCircuit_mat {n m : ℕ} (r : ℕ) (f : BitString (n + r) → BitString m) :
    (FinProbVectR.ofCircuit r f).mat = randomizedCorrMatrix r f := by
  rfl

/-- Construct a `FinProbVectR` morphism from a deterministic Boolean function (`r = 0`). -/
noncomputable def FinProbVectR.ofFun {n m : ℕ} (f : BitString n → BitString m) :
    FinProbVectR.Hom ⟨n⟩ ⟨m⟩ :=
  FinProbVectR.ofCircuit 0 (fun z ↦ f (bitLeft z))

theorem FinProbVectR.ofFun_mat {n m : ℕ} (f : BitString n → BitString m) :
    (FinProbVectR.ofFun f).mat = corrMatrix f := by
  ext ω α
  change randomizedCorrMatrix 0 (fun z ↦ f (bitLeft z)) ω α = corrMatrix f ω α
  rw [randomizedCorrMatrix_apply_eq_corrMatrix, corrMatrix_apply, corrMatrix_apply]
  congr 1
  rw [Fintype.sum_equiv (bitSplitEquiv n 0) _
    (fun p ↦ parityChar ω (f p.1) * parityChar α p.1)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_equiv bitZeroEquiv _ (fun _ ↦ parityChar ω (f x) * parityChar α x)]
    · simp
    · intro _; rfl
  · intro z
    simp only [bitSplitEquiv_apply]
    conv_lhs => rw [← bitAppend_bitLeft_bitRight z, parityChar_bitAppend]
    rw [bitLeft_bitAppend, parityChar_zero_left, mul_one]

/-- Unique Markov kernel underlying a `FinProbVectR` morphism. -/
noncomputable def FinProbVectR.Hom.toKernel {X Y : FinProbVectR} (g : FinProbVectR.Hom X Y) :
    BitString X.wires → PMF (BitString Y.wires) :=
  randomizedKernel g.exists_circuit.choose g.exists_circuit.choose_spec.choose

theorem FinProbVectR.Hom.mat_eq_kernelCorrMatrix {X Y : FinProbVectR}
    (g : FinProbVectR.Hom X Y) :
    g.mat = kernelCorrMatrix g.toKernel :=
  g.exists_circuit.choose_spec.choose_spec

theorem FinProbVectR.ofCircuit_toKernel {n m : ℕ} (r : ℕ)
    (f : BitString (n + r) → BitString m) :
    (FinProbVectR.ofCircuit r f).toKernel = randomizedKernel r f :=
  kernelCorrMatrix_injective (FinProbVectR.Hom.mat_eq_kernelCorrMatrix _).symm

theorem FinProbVectR.ofFun_toKernel {n m : ℕ} (f : BitString n → BitString m) :
    (FinProbVectR.ofFun f).toKernel = fun x ↦ PMF.pure (f x) := by
  apply kernelCorrMatrix_injective
  rw [← FinProbVectR.Hom.mat_eq_kernelCorrMatrix, FinProbVectR.ofFun_mat, kernelCorrMatrix_pure]

theorem FinProbVectR.hom_ext_toKernel {X Y : FinProbVectR} {f g : FinProbVectR.Hom X Y}
    (h : f.toKernel = g.toKernel) : f = g := by
  apply FinProbVectR.Hom.ext
  rw [f.mat_eq_kernelCorrMatrix, g.mat_eq_kernelCorrMatrix, h]

private theorem randomizedKernel_comp {n m k : ℕ}
    {r₁ r₂ : ℕ} (f₁ : BitString (n + r₁) → BitString m)
    (f₂ : BitString (m + r₂) → BitString k) :
    (fun x ↦ (randomizedKernel r₁ f₁ x).bind (randomizedKernel r₂ f₂)) =
      randomizedKernel (r₁ + r₂) (fun z ↦
        f₂ (bitAppend (f₁ (bitAppend (bitLeft z) (bitLeft (bitRight z))))
          (bitRight (bitRight z)))) := by
  funext x
  simp only [randomizedKernel, PMF.bind_map, Function.comp_def]
  have h1 :
      (uniformOfFintype (BitString r₁)).bind (fun ρ₁ ↦
        (uniformOfFintype (BitString r₂)).map fun ρ₂ ↦
          f₂ (bitAppend (f₁ (bitAppend x ρ₁)) ρ₂)) =
      (uniformOfFintype (BitString r₁ × BitString r₂)).map fun p ↦
        f₂ (bitAppend (f₁ (bitAppend x p.1)) p.2) :=
    uniformOfFintype_bind_map (fun ρ₁ ρ₂ ↦ f₂ (bitAppend (f₁ (bitAppend x ρ₁)) ρ₂))
  rw [h1]
  have h2 :
      (uniformOfFintype (BitString r₁ × BitString r₂)).map (bitSplitEquiv r₁ r₂).symm =
        uniformOfFintype (BitString (r₁ + r₂)) :=
    uniformOfFintype_map_equiv (bitSplitEquiv r₁ r₂).symm
  rw [← h2, PMF.map_comp]
  congr 1
  funext ⟨ρ₁, ρ₂⟩
  simp

private theorem randomizedKernel_tensor {n₁ m₁ n₂ m₂ : ℕ}
    {r₁ r₂ : ℕ} (f₁ : BitString (n₁ + r₁) → BitString m₁)
    (f₂ : BitString (n₂ + r₂) → BitString m₂) :
    kernelTensor (randomizedKernel r₁ f₁) (randomizedKernel r₂ f₂) =
      randomizedKernel (r₁ + r₂) (fun z ↦
        bitAppend
          (f₁ (bitAppend (bitLeft (bitLeft z)) (bitLeft (bitRight z))))
          (f₂ (bitAppend (bitRight (bitLeft z)) (bitRight (bitRight z))))) := by
  funext x
  simp only [kernelTensor_apply, indepProdPMF_eq_bind, randomizedKernel, PMF.bind_map,
    PMF.map_comp, Function.comp_def]
  have h1 :
      (uniformOfFintype (BitString r₁)).bind (fun ρ₁ ↦
        (uniformOfFintype (BitString r₂)).map fun ρ₂ ↦
          bitAppend (f₁ (bitAppend (bitLeft x) ρ₁)) (f₂ (bitAppend (bitRight x) ρ₂))) =
      (uniformOfFintype (BitString r₁ × BitString r₂)).map fun p ↦
        bitAppend (f₁ (bitAppend (bitLeft x) p.1)) (f₂ (bitAppend (bitRight x) p.2)) :=
    uniformOfFintype_bind_map _
  rw [h1]
  have h2 :
      (uniformOfFintype (BitString r₁ × BitString r₂)).map (bitSplitEquiv r₁ r₂).symm =
        uniformOfFintype (BitString (r₁ + r₂)) :=
    uniformOfFintype_map_equiv (bitSplitEquiv r₁ r₂).symm
  rw [← h2, PMF.map_comp]
  congr 1
  funext ⟨ρ₁, ρ₂⟩
  simp

noncomputable instance : Category FinProbVectR where
  Hom := FinProbVectR.Hom
  id X := FinProbVectR.ofFun id
  comp f g := ⟨g.mat * f.mat, by
    rcases f.exists_circuit with ⟨r₁, f₁, hf₁⟩
    rcases g.exists_circuit with ⟨r₂, f₂, hf₂⟩
    refine ⟨r₁ + r₂,
      fun z ↦ f₂ (bitAppend (f₁ (bitAppend (bitLeft z) (bitLeft (bitRight z))))
        (bitRight (bitRight z))), ?_⟩
    rw [randomizedCorrMatrix, ← randomizedKernel_comp, kernelCorrMatrix_comp]
    rw [hf₁, hf₂, randomizedCorrMatrix, randomizedCorrMatrix]⟩
  id_comp f := by
    apply FinProbVectR.Hom.ext
    change f.mat * (FinProbVectR.ofFun id).mat = f.mat
    rw [FinProbVectR.ofFun_mat, corrMatrix_id, Matrix.mul_one]
  comp_id f := by
    apply FinProbVectR.Hom.ext
    change (FinProbVectR.ofFun id).mat * f.mat = f.mat
    rw [FinProbVectR.ofFun_mat, corrMatrix_id, Matrix.one_mul]
  assoc f g h := by
    apply FinProbVectR.Hom.ext
    change h.mat * (g.mat * f.mat) = (h.mat * g.mat) * f.mat
    rw [Matrix.mul_assoc]

theorem FinProbVectR.id_mat (X : FinProbVectR) :
    (𝟙 X : X ⟶ X).mat = 1 := by
  change (FinProbVectR.ofFun id).mat = 1
  rw [FinProbVectR.ofFun_mat, corrMatrix_id]

theorem FinProbVectR.comp_mat {X Y Z : FinProbVectR} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).mat = g.mat * f.mat := by
  rfl

theorem FinProbVectR.comp_toKernel {X Y Z : FinProbVectR} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toKernel = fun x ↦ (f.toKernel x).bind g.toKernel := by
  apply kernelCorrMatrix_injective
  rw [← (f ≫ g).mat_eq_kernelCorrMatrix, FinProbVectR.comp_mat, kernelCorrMatrix_comp,
    ← f.mat_eq_kernelCorrMatrix, ← g.mat_eq_kernelCorrMatrix]

theorem FinProbVectR.id_toKernel (X : FinProbVectR) :
    (𝟙 X : X ⟶ X).toKernel = PMF.pure :=
  FinProbVectR.ofFun_toKernel id

/-- Tensor product of morphisms in `FinProbVectR`. -/
noncomputable def FinProbVectR.tensorHom {X₁ Y₁ X₂ Y₂ : FinProbVectR}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    FinProbVectR.Hom ⟨X₁.wires + X₂.wires⟩ ⟨Y₁.wires + Y₂.wires⟩ :=
  ⟨kernelCorrMatrix (kernelTensor f.toKernel g.toKernel), by
    refine ⟨f.exists_circuit.choose + g.exists_circuit.choose,
      fun z ↦ bitAppend
        (f.exists_circuit.choose_spec.choose
          (bitAppend (bitLeft (bitLeft z)) (bitLeft (bitRight z))))
        (g.exists_circuit.choose_spec.choose
          (bitAppend (bitRight (bitLeft z)) (bitRight (bitRight z)))), ?_⟩
    rw [randomizedCorrMatrix, ← randomizedKernel_tensor]
    rfl⟩

theorem FinProbVectR.tensorHom_toKernel {X₁ Y₁ X₂ Y₂ : FinProbVectR}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (FinProbVectR.tensorHom f g).toKernel = kernelTensor f.toKernel g.toKernel := by
  apply kernelCorrMatrix_injective
  rw [← (FinProbVectR.tensorHom f g).mat_eq_kernelCorrMatrix]
  rfl

theorem FinProbVectR.tensorHom_mat_apply {X₁ Y₁ X₂ Y₂ : FinProbVectR}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (ω₁ : BitString Y₁.wires) (ω₂ : BitString Y₂.wires)
    (α₁ : BitString X₁.wires) (α₂ : BitString X₂.wires) :
    (FinProbVectR.tensorHom f g).mat (bitAppend ω₁ ω₂) (bitAppend α₁ α₂) =
      f.mat ω₁ α₁ * g.mat ω₂ α₂ := by
  change kernelCorrMatrix (kernelTensor f.toKernel g.toKernel)
    (bitAppend ω₁ ω₂) (bitAppend α₁ α₂) = _
  rw [kernelCorrMatrix_tensor, ← f.mat_eq_kernelCorrMatrix, ← g.mat_eq_kernelCorrMatrix]

/-- Canonical isomorphism induced by a wire-count equality in `FinProbVectR`. -/
noncomputable def FinProbVectR.castIso {n m : ℕ} (h : n = m) :
    (⟨n⟩ : FinProbVectR) ≅ ⟨m⟩ where
  hom := FinProbVectR.ofFun (bitCast h)
  inv := FinProbVectR.ofFun (bitCast h.symm)
  hom_inv_id := by
    apply FinProbVectR.Hom.ext
    rw [FinProbVectR.comp_mat, FinProbVectR.ofFun_mat, FinProbVectR.ofFun_mat,
      ← corrMatrix_comp, FinProbVectR.id_mat]
    have hcomp : bitCast h.symm ∘ bitCast h = id := funext fun x ↦ by simp
    rw [hcomp, corrMatrix_id]
  inv_hom_id := by
    apply FinProbVectR.Hom.ext
    rw [FinProbVectR.comp_mat, FinProbVectR.ofFun_mat, FinProbVectR.ofFun_mat,
      ← corrMatrix_comp, FinProbVectR.id_mat]
    have hcomp : bitCast h ∘ bitCast h.symm = id := funext fun x ↦ by simp
    rw [hcomp, corrMatrix_id]

theorem FinProbVectR.castIso_hom_toKernel {n m : ℕ} (h : n = m) :
    (FinProbVectR.castIso h).hom.toKernel = fun x ↦ PMF.pure (bitCast h x) :=
  FinProbVectR.ofFun_toKernel _

noncomputable instance : MonoidalCategoryStruct FinProbVectR where
  tensorObj X Y := ⟨X.wires + Y.wires⟩
  whiskerLeft X _ _ f := FinProbVectR.tensorHom (𝟙 X) f
  whiskerRight f Y := FinProbVectR.tensorHom f (𝟙 Y)
  tensorHom := FinProbVectR.tensorHom
  tensorUnit := ⟨0⟩
  associator X Y Z := FinProbVectR.castIso (Nat.add_assoc X.wires Y.wires Z.wires)
  leftUnitor X := FinProbVectR.castIso (Nat.zero_add X.wires)
  rightUnitor X := FinProbVectR.castIso (Nat.add_zero X.wires)

/-- PROP object property: tensor product is wire-count addition (`main.tex:388`). -/
@[simp]
theorem FinProbVectR.tensorObj_wires (X Y : FinProbVectR) :
    (X ⊗ Y).wires = X.wires + Y.wires := by
  rfl

/-- PROP unit property: the monoidal unit has `0` wires (`main.tex:388`). -/
@[simp]
theorem FinProbVectR.tensorUnit_wires :
    (𝟙_ FinProbVectR).wires = 0 := by
  rfl

theorem FinProbVectR.tensorHom_eq_toKernel {X₁ Y₁ X₂ Y₂ : FinProbVectR}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).toKernel = kernelTensor f.toKernel g.toKernel :=
  FinProbVectR.tensorHom_toKernel f g

theorem FinProbVectR.whiskerLeft_toKernel (X : FinProbVectR) {Y₁ Y₂ : FinProbVectR} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).toKernel = kernelTensor PMF.pure f.toKernel := by
  change (FinProbVectR.tensorHom (𝟙 X) f).toKernel = kernelTensor PMF.pure f.toKernel
  rw [FinProbVectR.tensorHom_toKernel, FinProbVectR.id_toKernel]

theorem FinProbVectR.whiskerRight_toKernel {X₁ X₂ : FinProbVectR} (f : X₁ ⟶ X₂) (Y : FinProbVectR) :
    (f ▷ Y).toKernel = kernelTensor f.toKernel PMF.pure := by
  change (FinProbVectR.tensorHom f (𝟙 Y)).toKernel = kernelTensor f.toKernel PMF.pure
  rw [FinProbVectR.tensorHom_toKernel, FinProbVectR.id_toKernel]

theorem FinProbVectR.associator_hom_toKernel (X Y Z : FinProbVectR) :
    (α_ X Y Z).hom.toKernel =
      fun z ↦ PMF.pure (bitCast (Nat.add_assoc X.wires Y.wires Z.wires) z) :=
  FinProbVectR.ofFun_toKernel _

theorem FinProbVectR.associator_inv_toKernel (X Y Z : FinProbVectR) :
    (α_ X Y Z).inv.toKernel =
      fun z ↦ PMF.pure (bitCast (Nat.add_assoc X.wires Y.wires Z.wires).symm z) :=
  FinProbVectR.ofFun_toKernel _

theorem FinProbVectR.leftUnitor_hom_toKernel (X : FinProbVectR) :
    (λ_ X).hom.toKernel = fun z ↦ PMF.pure (bitCast (Nat.zero_add X.wires) z) :=
  FinProbVectR.ofFun_toKernel _

theorem FinProbVectR.leftUnitor_inv_toKernel (X : FinProbVectR) :
    (λ_ X).inv.toKernel = fun z ↦ PMF.pure (bitCast (Nat.zero_add X.wires).symm z) :=
  FinProbVectR.ofFun_toKernel _

theorem FinProbVectR.rightUnitor_hom_toKernel (X : FinProbVectR) :
    (ρ_ X).hom.toKernel = fun z ↦ PMF.pure (bitCast (Nat.add_zero X.wires) z) :=
  FinProbVectR.ofFun_toKernel _

theorem FinProbVectR.rightUnitor_inv_toKernel (X : FinProbVectR) :
    (ρ_ X).inv.toKernel = fun z ↦ PMF.pure (bitCast (Nat.add_zero X.wires).symm z) :=
  FinProbVectR.ofFun_toKernel _

theorem FinProbVectR.associator_hom_eq_castIso (X Y Z : FinProbVectR) :
    (α_ X Y Z).hom = (FinProbVectR.castIso (Nat.add_assoc X.wires Y.wires Z.wires)).hom := by
  rfl

theorem FinProbVectR.leftUnitor_hom_eq_castIso (X : FinProbVectR) :
    (λ_ X).hom = (FinProbVectR.castIso (Nat.zero_add X.wires)).hom := by
  rfl

theorem FinProbVectR.leftUnitor_inv_eq_castIso (X : FinProbVectR) :
    (λ_ X).inv = (FinProbVectR.castIso (Nat.zero_add X.wires).symm).hom := by
  rfl

theorem FinProbVectR.rightUnitor_hom_eq_castIso (X : FinProbVectR) :
    (ρ_ X).hom = (FinProbVectR.castIso (Nat.add_zero X.wires)).hom := by
  rfl

theorem FinProbVectR.rightUnitor_inv_eq_castIso (X : FinProbVectR) :
    (ρ_ X).inv = (FinProbVectR.castIso (Nat.add_zero X.wires).symm).hom := by
  rfl

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  rw [PMF.map, PMF.pure_bind, Function.comp_apply]

private theorem indepProdPMF_bind {n₁ m₁ n₂ m₂ : ℕ}
    (p : PMF (BitString n₁)) (q : PMF (BitString n₂))
    (K₁ : BitString n₁ → PMF (BitString m₁)) (K₂ : BitString n₂ → PMF (BitString m₂)) :
    (indepProdPMF p q).bind (kernelTensor K₁ K₂) =
      indepProdPMF (p.bind K₁) (q.bind K₂) := by
  simp only [indepProdPMF_eq_bind, PMF.bind_bind]
  congr 1
  funext x
  simp only [PMF.bind_map, Function.comp_def, kernelTensor_apply, indepProdPMF_eq_bind,
    bitLeft_bitAppend, bitRight_bitAppend]
  rw [PMF.bind_comm]
  congr 1
  funext y
  simp only [PMF.map_bind]

noncomputable instance : MonoidalCategory FinProbVectR :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ ↦ by
      apply FinProbVectR.hom_ext_toKernel
      rw [FinProbVectR.tensorHom_eq_toKernel, FinProbVectR.id_toKernel, FinProbVectR.id_toKernel,
        FinProbVectR.id_toKernel]
      funext z
      simp [kernelTensor_apply, indepProdPMF_eq_bind])
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ by
      apply FinProbVectR.hom_ext_toKernel
      simp only [FinProbVectR.comp_toKernel, FinProbVectR.tensorHom_eq_toKernel]
      funext z
      simp only [kernelTensor_apply]
      exact indepProdPMF_bind _ _ _ _)
    (associator_naturality := fun f₁ f₂ f₃ ↦ by
      apply FinProbVectR.hom_ext_toKernel
      simp only [FinProbVectR.comp_toKernel, FinProbVectR.tensorHom_eq_toKernel,
        FinProbVectR.associator_hom_toKernel]
      funext z
      simp only [PMF.pure_bind, kernelTensor_apply, indepProdPMF_eq_bind, PMF.map, PMF.bind_bind,
        Function.comp_def]
      have hL : bitLeft (bitLeft z) = bitLeft (bitCast (Nat.add_assoc _ _ _) z) := by
        funext i
        simp only [bitLeft_apply, bitCast_apply]
        apply congrArg z; ext
        simp only [Fin.val_cast, Fin.val_castAdd]
      have hM : bitRight (bitLeft z) = bitLeft (bitRight (bitCast (Nat.add_assoc _ _ _) z)) := by
        funext i
        simp only [bitLeft_apply, bitRight_apply, bitCast_apply]
        apply congrArg z; ext
        simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
      have hR : bitRight z = bitRight (bitRight (bitCast (Nat.add_assoc _ _ _) z)) := by
        funext i
        simp only [bitRight_apply, bitCast_apply]
        apply congrArg z; ext
        simp only [Fin.val_cast, Fin.val_natAdd, FinProbVectR.tensorObj_wires]
        omega
      rw [hL, hM, hR]
      congr 1; funext a
      congr 1; funext b
      congr 1; funext c
      congr 1; funext i
      simp only [bitCast_apply, bitAppend_apply, Fin.val_cast, FinProbVectR.tensorObj_wires]
      split_ifs <;> first
        | omega
        | rfl
        | (congr 1; ext; dsimp only; omega))
    (leftUnitor_naturality := fun f ↦ by
      apply FinProbVectR.hom_ext_toKernel
      simp only [FinProbVectR.comp_toKernel, FinProbVectR.tensorHom_eq_toKernel,
        FinProbVectR.id_toKernel, FinProbVectR.leftUnitor_hom_toKernel]
      funext z
      simp only [PMF.pure_bind, kernelTensor_apply, indepProdPMF_eq_bind, PMF.map, PMF.bind_bind,
        Function.comp_def]
      have hz : bitRight z = bitCast (Nat.zero_add _) z := by
        funext i
        simp only [bitRight_apply, bitCast_apply]
        apply congrArg z; ext
        simp only [Fin.val_cast, Fin.val_natAdd, FinProbVectR.tensorUnit_wires]
        omega
      rw [hz]
      conv_rhs => rw [← PMF.bind_pure (f.toKernel (bitCast (Nat.zero_add _) z))]
      congr 1; funext y
      congr 1; funext i
      simp only [bitCast_apply, bitAppend_apply, Fin.val_cast, FinProbVectR.tensorUnit_wires]
      split_ifs <;> first | omega | rfl)
    (rightUnitor_naturality := fun f ↦ by
      apply FinProbVectR.hom_ext_toKernel
      simp only [FinProbVectR.comp_toKernel, FinProbVectR.tensorHom_eq_toKernel,
        FinProbVectR.id_toKernel, FinProbVectR.rightUnitor_hom_toKernel]
      funext z
      simp only [PMF.pure_bind, kernelTensor_apply, indepProdPMF_eq_bind, PMF.map, PMF.bind_bind,
        Function.comp_def]
      have hz : bitLeft z = bitCast (Nat.add_zero _) z := by
        funext i
        simp only [bitLeft_apply, bitCast_apply]
        apply congrArg z; ext
        simp only [Fin.val_cast, Fin.val_castAdd]
      rw [hz]
      conv_rhs => rw [← PMF.bind_pure (f.toKernel (bitCast (Nat.add_zero _) z))]
      congr 1; funext y
      congr 1; funext i
      simp only [bitCast_apply, bitAppend_apply, Fin.val_cast]
      split_ifs <;> first | omega | rfl)
    (pentagon := fun W X Y Z ↦ by
      apply FinProbVectR.hom_ext_toKernel
      simp only [FinProbVectR.comp_toKernel, FinProbVectR.tensorHom_eq_toKernel,
        FinProbVectR.id_toKernel, FinProbVectR.associator_hom_toKernel]
      funext w
      simp only [PMF.pure_bind, kernelTensor_apply, indepProdPMF_eq_bind, pmf_map_pure]
      congr 1
      funext i
      simp only [bitCast_apply, bitAppend_apply, bitLeft_apply, bitRight_apply,
        Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, FinProbVectR.tensorObj_wires]
      split_ifs <;> first
        | omega
        | (apply congrArg w; ext
           first
             | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                  FinProbVectR.tensorObj_wires]; done)
             | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                  FinProbVectR.tensorObj_wires]; omega)))
    (triangle := fun X Y ↦ by
      apply FinProbVectR.hom_ext_toKernel
      simp only [FinProbVectR.comp_toKernel, FinProbVectR.tensorHom_eq_toKernel,
        FinProbVectR.id_toKernel, FinProbVectR.associator_hom_toKernel,
        FinProbVectR.leftUnitor_hom_toKernel, FinProbVectR.rightUnitor_hom_toKernel]
      funext w
      simp only [PMF.pure_bind, kernelTensor_apply, indepProdPMF_eq_bind, pmf_map_pure]
      congr 1
      funext i
      simp only [bitCast_apply, bitAppend_apply, bitLeft_apply, bitRight_apply]
      split_ifs <;> first
        | omega
        | (apply congrArg w; ext
           first
             | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                  FinProbVectR.tensorObj_wires, FinProbVectR.tensorUnit_wires]; done)
             | (simp only [Fin.val_cast, Fin.val_natAdd,
                  FinProbVectR.tensorObj_wires, FinProbVectR.tensorUnit_wires]; omega)))

/-- Wire-swap braiding isomorphism in `FinProbVectR`. -/
noncomputable def FinProbVectR.braidIso (X Y : FinProbVectR) : X ⊗ Y ≅ Y ⊗ X where
  hom := FinProbVectR.ofFun (bitSwap X.wires Y.wires)
  inv := FinProbVectR.ofFun (bitSwap Y.wires X.wires)
  hom_inv_id := by
    apply FinProbVectR.hom_ext_toKernel
    simp only [FinProbVectR.comp_toKernel, FinProbVectR.ofFun_toKernel, FinProbVectR.id_toKernel]
    funext z
    simp
  inv_hom_id := by
    apply FinProbVectR.hom_ext_toKernel
    simp only [FinProbVectR.comp_toKernel, FinProbVectR.ofFun_toKernel, FinProbVectR.id_toKernel]
    funext z
    simp

noncomputable instance : BraidedCategory FinProbVectR where
  braiding := FinProbVectR.braidIso
  braiding_naturality_left f Z := by
    apply FinProbVectR.hom_ext_toKernel
    simp only [FinProbVectR.comp_toKernel, FinProbVectR.whiskerRight_toKernel,
      FinProbVectR.whiskerLeft_toKernel, FinProbVectR.braidIso, FinProbVectR.ofFun_toKernel]
    funext z
    simp only [PMF.pure_bind, kernelTensor_apply, indepProdPMF_eq_bind, PMF.bind_bind,
      pmf_map_pure, bitSwap_apply, bitLeft_bitAppend, bitRight_bitAppend]
    rw [PMF.map]
    rfl
  braiding_naturality_right X {_ _} f := by
    apply FinProbVectR.hom_ext_toKernel
    simp only [FinProbVectR.comp_toKernel, FinProbVectR.whiskerLeft_toKernel,
      FinProbVectR.whiskerRight_toKernel, FinProbVectR.braidIso, FinProbVectR.ofFun_toKernel]
    funext z
    simp only [PMF.pure_bind, kernelTensor_apply, indepProdPMF_eq_bind, PMF.bind_map,
      pmf_map_pure, Function.comp_def, bitSwap_apply, bitLeft_bitAppend, bitRight_bitAppend]
  hexagon_forward X Y Z := by
    apply FinProbVectR.hom_ext_toKernel
    simp only [FinProbVectR.comp_toKernel, FinProbVectR.whiskerRight_toKernel,
      FinProbVectR.whiskerLeft_toKernel, FinProbVectR.associator_hom_toKernel,
      FinProbVectR.braidIso, FinProbVectR.ofFun_toKernel]
    funext w
    simp only [PMF.pure_bind, kernelTensor_apply, indepProdPMF_eq_bind, pmf_map_pure]
    congr 1
    funext i
    simp only [bitCast_apply, bitSwap_apply, bitAppend_apply, bitLeft_apply, bitRight_apply,
      Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, FinProbVectR.tensorObj_wires]
    split_ifs <;> first
      | omega
      | (apply congrArg w; ext
         first
           | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                FinProbVectR.tensorObj_wires]; done)
           | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                FinProbVectR.tensorObj_wires]; omega))
  hexagon_reverse X Y Z := by
    apply FinProbVectR.hom_ext_toKernel
    simp only [FinProbVectR.comp_toKernel, FinProbVectR.whiskerLeft_toKernel,
      FinProbVectR.whiskerRight_toKernel, FinProbVectR.associator_inv_toKernel,
      FinProbVectR.braidIso, FinProbVectR.ofFun_toKernel]
    funext w
    simp only [PMF.pure_bind, kernelTensor_apply, indepProdPMF_eq_bind, pmf_map_pure]
    congr 1
    funext i
    simp only [bitCast_apply, bitSwap_apply, bitAppend_apply, bitLeft_apply, bitRight_apply,
      Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, FinProbVectR.tensorObj_wires]
    split_ifs <;> first
      | omega
      | (apply congrArg w; ext
         first
           | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                FinProbVectR.tensorObj_wires]; done)
           | (simp only [Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                FinProbVectR.tensorObj_wires]; omega))

noncomputable instance : SymmetricCategory FinProbVectR where
  symmetry X Y := by
    apply FinProbVectR.hom_ext_toKernel
    simp only [FinProbVectR.comp_toKernel, FinProbVectR.id_toKernel]
    change (fun z ↦ ((FinProbVectR.ofFun (bitSwap X.wires Y.wires)).toKernel z).bind
        (FinProbVectR.ofFun (bitSwap Y.wires X.wires)).toKernel) = PMF.pure
    rw [FinProbVectR.ofFun_toKernel, FinProbVectR.ofFun_toKernel]
    funext z
    simp

theorem FinProbVectR.braiding_hom_toKernel (X Y : FinProbVectR) :
    (β_ X Y).hom.toKernel = fun z ↦ PMF.pure (bitSwap X.wires Y.wires z) :=
  FinProbVectR.ofFun_toKernel _

/-- Embed a deterministic `FinProbVect` morphism directly into `FinProbVectR` with explicit
wire-count objects. -/
noncomputable def FinProbVectR.ofDet {X Y : FinProbVect} (f : X ⟶ Y) :
    (⟨X.wires⟩ : FinProbVectR) ⟶ ⟨Y.wires⟩ :=
  FinProbVectR.ofFun f.toFun

theorem FinProbVectR.ofDet_mat {X Y : FinProbVect} (f : X ⟶ Y) :
    (FinProbVectR.ofDet f).mat = f.mat := by
  change (FinProbVectR.ofFun f.toFun).mat = f.mat
  rw [FinProbVectR.ofFun_mat, ← f.mat_eq_corrMatrix]

theorem FinProbVectR.ofDet_toKernel {X Y : FinProbVect} (f : X ⟶ Y) :
    (FinProbVectR.ofDet f).toKernel = fun x ↦ PMF.pure (f.toFun x) :=
  FinProbVectR.ofFun_toKernel f.toFun

/-- Faithful inclusion functor `FinProbVect ⥤ FinProbVectR` (`main.tex:388`). -/
@[expose] noncomputable def finProbVectToR : FinProbVect ⥤ FinProbVectR where
  obj X := ⟨X.wires⟩
  map f := FinProbVectR.ofDet f
  map_id X := by
    apply FinProbVectR.hom_ext_toKernel
    rw [FinProbVectR.ofDet_toKernel, FinProbVect.id_toFun, FinProbVectR.id_toKernel]
    rfl
  map_comp f g := by
    apply FinProbVectR.hom_ext_toKernel
    rw [FinProbVectR.ofDet_toKernel, FinProbVect.comp_toFun, FinProbVectR.comp_toKernel,
      FinProbVectR.ofDet_toKernel, FinProbVectR.ofDet_toKernel]
    funext x
    simp

theorem finProbVectToR_map_mat {X Y : FinProbVect} (f : X ⟶ Y) :
    (finProbVectToR.map f).mat = f.mat :=
  FinProbVectR.ofDet_mat f

instance : finProbVectToR.Faithful where
  map_injective {X Y} f g h := by
    have hmat : f.mat = g.mat := by
      rw [← finProbVectToR_map_mat f, ← finProbVectToR_map_mat g, h]
    exact FinProbVect.Hom.ext hmat

/-- Faithful embedding `FinProbVectR ⥤ FGModuleCat ℝ` (`FinProbVect_R ⊆ FinVect`). -/
noncomputable def finProbVectRToFGModule : FinProbVectR ⥤ FGModuleCat ℝ where
  obj X := FGModuleCat.of ℝ (DistSpace X.wires)
  map f := FGModuleCat.ofHom (Matrix.mulVecLin f.mat)
  map_id X := by
    apply FGModuleCat.hom_ext
    change Matrix.mulVecLin (𝟙 X : X ⟶ X).mat = LinearMap.id
    rw [FinProbVectR.id_mat, Matrix.mulVecLin_one]
  map_comp f g := by
    apply FGModuleCat.hom_ext
    change Matrix.mulVecLin (f ≫ g).mat =
      (Matrix.mulVecLin g.mat).comp (Matrix.mulVecLin f.mat)
    rw [FinProbVectR.comp_mat, Matrix.mulVecLin_mul]

instance : finProbVectRToFGModule.Faithful where
  map_injective {X Y} f g h := by
    have hlin : Matrix.mulVecLin f.mat = Matrix.mulVecLin g.mat :=
      congrArg (fun φ ↦ φ.hom.hom) h
    have hmat : f.mat = g.mat := by
      ext ω α
      have hα := congrFun (congrArg (fun φ ↦ φ (Pi.single α 1)) hlin) ω
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hα
    exact FinProbVectR.Hom.ext hmat

/-! ### The random gate $\ket{0}$, the cut rule, and AND non-cut (§3.2) -/

/-- Random bit generator $\ket{0} : 0 \to 1$ in `FinProbVectR`, producing a uniform random bit
(`main.tex:386`). -/
noncomputable def randomGate : (⟨0⟩ : FinProbVectR) ⟶ ⟨1⟩ :=
  FinProbVectR.ofCircuit 1 (fun z ↦ bitRight z)

theorem randomGate_toKernel (x : BitString 0) :
    randomGate.toKernel x = uniformOfFintype (BitString 1) := by
  change (FinProbVectR.ofCircuit 1 (fun z ↦ bitRight z)).toKernel x = _
  rw [FinProbVectR.ofCircuit_toKernel, randomizedKernel]
  have hid : (fun ρ : BitString 1 ↦ bitRight (bitAppend x ρ)) = id := by
    funext ρ; simp
  rw [hid, PMF.map_id]

/-- Matrix entries of `randomGate`: $\ket{0} = [1, 0]^\intercal$ (`main.tex:386`). -/
theorem randomGate_mat (ω : BitString 1) (α : BitString 0) :
    randomGate.mat ω α = if ω 0 = false then 1 else 0 := by
  change randomizedCorrMatrix 1 (fun z ↦ bitRight z) ω α = _
  rw [randomizedCorrMatrix_apply_eq_corrMatrix, corrMatrix_apply]
  have hsum :
      ∑ z : BitString (0 + 1),
        parityChar ω (bitRight z) * parityChar (bitAppend α 0) z =
      ∑ ρ : BitString 1, parityChar ω ρ := by
    rw [Fintype.sum_equiv (bitSplitEquiv 0 1) _ (fun p ↦ parityChar ω p.2)]
    · rw [Fintype.sum_prod_type]
      rw [Fintype.sum_equiv bitZeroEquiv _ (fun _ ↦ ∑ ρ : BitString 1, parityChar ω ρ)]
      · simp
      · intro _; rfl
    · intro z
      simp only [bitSplitEquiv_apply]
      conv_lhs => rw [← bitAppend_bitLeft_bitRight z, parityChar_bitAppend]
      have hα : α = 0 := funext fun i ↦ Fin.elim0 i
      rw [hα, parityChar_zero_left, parityChar_zero_left, mul_one, mul_one,
        bitAppend_bitLeft_bitRight]
  rw [hsum, sum_parityChar]
  have hiff : ω = 0 ↔ ω 0 = false := by
    constructor
    · intro h; simp [h, Bool.zero_eq_false]
    · intro h; funext i; fin_cases i; exact h
  simp only [hiff]
  split_ifs
  · norm_num
  · simp

/-- Duality between `eraseGate` and `randomGate`: $!^\dagger = \ket{0}$ (`main.tex:386`). -/
theorem randomGate_eq_eraseGate_transpose :
    randomGate.mat = (FinProbVectR.ofDet eraseGate).matᵀ := by
  ext ω α
  rw [Matrix.transpose_apply, FinProbVectR.ofDet_mat, eraseGate_mat, randomGate_mat]

/-- Helper: multiplying on the right by `(λ_ ⟨1⟩).inv` reindexes column `α` to
`bitAppend Fin.elim0 α`. -/
private theorem leftUnitor_inv_comp_mat {Y : FinProbVectR}
    (g : (⟨0 + 1⟩ : FinProbVectR) ⟶ Y) (ω : BitString Y.wires) (α : BitString 1) :
    ((λ_ (⟨1⟩ : FinProbVectR)).inv ≫ g).mat ω α = g.mat ω (bitAppend Fin.elim0 α) := by
  rw [FinProbVectR.comp_mat, Matrix.mul_apply]
  have hl : (λ_ (⟨1⟩ : FinProbVectR)).inv.mat = corrMatrix (bitCast (Nat.zero_add 1).symm) :=
    FinProbVectR.ofFun_mat _
  rw [hl]
  have hcol : ∀ β : BitString (0 + 1),
      corrMatrix (bitCast (Nat.zero_add 1).symm) β α =
        if β = bitAppend Fin.elim0 α then 1 else 0 := by
    intro β
    have hlin : bitCast (Nat.zero_add 1).symm =
        fun x : BitString 1 ↦ (Matrix.of fun _ _ ↦ true : Matrix (Fin 1) (Fin 1) Bool) *ᵥ x := by
      funext x i; fin_cases i; simp [bitCast_apply, Matrix.mulVec, dotProduct, Bool.mul_eq_and]
    rw [hlin, corrMatrix_mulVec]
    have hiff :
        (Matrix.of fun _ _ ↦ true : Matrix (Fin 1) (Fin 1) Bool)ᵀ *ᵥ β = α ↔
          β = bitAppend Fin.elim0 α := by
      constructor
      · intro h
        funext i; fin_cases i
        have h0 := congrFun h 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
          Matrix.of_apply, Bool.mul_eq_and, Bool.true_and] at h0
        change β 0 = bitAppend Fin.elim0 α 0
        rw [h0]
        exact (bitAppend_natAdd (Fin.elim0 : BitString 0) α 0).symm
      · rintro rfl
        funext i; fin_cases i
        simp [Matrix.mulVec, dotProduct, Bool.mul_eq_and, bitAppend_apply]
    simp only [hiff]
  simp_rw [hcol]
  change (∑ β : BitString (0 + 1), g.mat ω β * if β = bitAppend Fin.elim0 α then 1 else 0) = _
  rw [Finset.sum_eq_single (bitAppend Fin.elim0 α)]
  · simp
  · intro β _ hβ; simp [hβ]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: entry formula for composing `(randomGate ⊗ₘ 𝟙 ⟨1⟩)` with any 2-to-1 deterministic gate
`G : ⟨2⟩ ⟶ ⟨1⟩`. -/
private theorem random_tensor_id_comp_gate_mat (G : (⟨2⟩ : FinProbVect) ⟶ ⟨1⟩)
    (ω α : BitString 1) :
    ((λ_ (⟨1⟩ : FinProbVectR)).inv ≫ (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
        FinProbVectR.ofDet G).mat ω α =
      G.mat ω (bitAppend (0 : BitString 1) α) := by
  rw [leftUnitor_inv_comp_mat, FinProbVectR.comp_mat, Matrix.mul_apply,
    FinProbVectR.ofDet_mat]
  change (∑ j : BitString (1 + 1),
    G.mat ω j * (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)).mat j (bitAppend Fin.elim0 α)) = _
  rw [Fintype.sum_equiv (bitSplitEquiv 1 1) _ (fun p ↦
    G.mat ω (bitAppend p.1 p.2) *
      (randomGate.mat p.1 Fin.elim0 * FinProbVectR.Hom.mat (𝟙 (⟨1⟩ : FinProbVectR)) p.2 α))]
  · rw [Fintype.sum_prod_type]
    simp_rw [randomGate_mat, FinProbVectR.id_mat, Matrix.one_apply]
    rw [Finset.sum_eq_single (0 : BitString 1)]
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβ; simp [hβ]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro β _ hβ
      have hne : β 0 ≠ false := fun h0 ↦ hβ (funext fun i ↦ by fin_cases i; exact h0)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro β
    simp only [bitSplitEquiv_apply]
    conv_lhs => rw [← bitAppend_bitLeft_bitRight β]
    congr 1
    exact FinProbVectR.tensorHom_mat_apply randomGate (𝟙 (⟨1⟩ : FinProbVectR)) _ _ _ _

/-- Matrix entries of $W_\oplus (\ket{0} \otimes I) = \begin{bmatrix} 1 & 0 \\ 0 & 0
\end{bmatrix}$ (`main.tex:397-402`). -/
theorem xor_random_mat (ω α : BitString 1) :
    ((λ_ (⟨1⟩ : FinProbVectR)).inv ≫ (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
        FinProbVectR.ofDet xorGate).mat ω α =
      if ω 0 = false ∧ α 0 = false then 1 else 0 := by
  rw [random_tensor_id_comp_gate_mat, xorGate_mat]
  have h0 : (bitAppend (0 : BitString 1) α) 0 = false := by
    simp [bitAppend_apply, Bool.zero_eq_false]
  have h1 : (bitAppend (0 : BitString 1) α) 1 = α 0 := by
    simp [bitAppend_apply]
  rw [h0, h1]
  cases ω 0 <;> cases α 0 <;> simp

/-- **The cut rule (left random)** (`main.tex:391-402`):
$W_\oplus (\ket{0} \otimes I) = \ket{0} \bra{0} = \ket{0} \circ W_!$. -/
theorem cut_rule_left :
    (λ_ (⟨1⟩ : FinProbVectR)).inv ≫ (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
        FinProbVectR.ofDet xorGate =
      FinProbVectR.ofDet eraseGate ≫ randomGate := by
  apply FinProbVectR.Hom.ext
  ext ω α
  rw [xor_random_mat, FinProbVectR.comp_mat, Matrix.mul_apply, FinProbVectR.ofDet_mat]
  rw [Fintype.sum_equiv bitZeroEquiv _ (fun _ ↦
    randomGate.mat ω Fin.elim0 * eraseGate.mat Fin.elim0 α)]
  · simp only [Fintype.sum_unique, randomGate_mat, eraseGate_mat]
    cases ω 0 <;> cases α 0 <;> norm_num
  · intro u
    have hu : u = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rw [hu]

/-- **The cut rule (right random)** (symmetric form of `main.tex:391`):
$W_\oplus (I \otimes \ket{0}) = \ket{0} \bra{0} = \ket{0} \circ W_!$. -/
theorem cut_rule_right :
    (ρ_ (⟨1⟩ : FinProbVectR)).inv ≫ (𝟙 (⟨1⟩ : FinProbVectR) ⊗ₘ randomGate) ≫
        FinProbVectR.ofDet xorGate =
      FinProbVectR.ofDet eraseGate ≫ randomGate := by
  have hcomm : (β_ (⟨1⟩ : FinProbVectR) ⟨1⟩).hom ≫ FinProbVectR.ofDet xorGate =
      FinProbVectR.ofDet xorGate := by
    apply FinProbVectR.hom_ext_toKernel
    rw [FinProbVectR.comp_toKernel]
    change (fun z ↦ ((FinProbVectR.ofFun (bitSwap 1 1)).toKernel z).bind
        (FinProbVectR.ofDet xorGate).toKernel) =
      (FinProbVectR.ofDet xorGate).toKernel
    rw [FinProbVectR.ofFun_toKernel, FinProbVectR.ofDet_toKernel, xorGate_toFun]
    funext z
    simp only [PMF.pure_bind]
    congr 1
    funext i
    fin_cases i
    simp only [xorFun_apply, bitSwap_apply, bitAppend_apply, bitLeft_apply, bitRight_apply]
    exact Bool.xor_comm _ _
  have hbraid : (ρ_ (⟨1⟩ : FinProbVectR)).inv ≫ (𝟙 (⟨1⟩ : FinProbVectR) ⊗ₘ randomGate) =
      (λ_ (⟨1⟩ : FinProbVectR)).inv ≫ (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
        (β_ (⟨1⟩ : FinProbVectR) ⟨1⟩).hom := by
    apply FinProbVectR.hom_ext_toKernel
    simp only [FinProbVectR.comp_toKernel, FinProbVectR.tensorHom_eq_toKernel,
      FinProbVectR.id_toKernel, FinProbVectR.rightUnitor_inv_toKernel,
      FinProbVectR.leftUnitor_inv_toKernel]
    change (fun x ↦ (PMF.pure (bitCast (Nat.add_zero 1).symm x)).bind
        (kernelTensor PMF.pure randomGate.toKernel)) =
      fun x ↦ (PMF.pure (bitCast (Nat.zero_add 1).symm x)).bind fun y ↦
        (kernelTensor randomGate.toKernel PMF.pure y).bind
          (FinProbVectR.ofFun (bitSwap 1 1)).toKernel
    rw [FinProbVectR.ofFun_toKernel]
    funext x
    simp only [PMF.pure_bind, kernelTensor_apply, indepProdPMF_eq_bind, PMF.map, PMF.bind_bind,
      Function.comp_def]
    congr 1
    · congr 1
      funext i
      exact Fin.elim0 i
    · funext y
      congr 1
      funext i
      fin_cases i <;>
        simp [bitSwap_apply, bitAppend_apply, bitLeft_apply, bitRight_apply]
  calc
    (ρ_ (⟨1⟩ : FinProbVectR)).inv ≫ (𝟙 (⟨1⟩ : FinProbVectR) ⊗ₘ randomGate) ≫
        FinProbVectR.ofDet xorGate
      = ((ρ_ (⟨1⟩ : FinProbVectR)).inv ≫ (𝟙 (⟨1⟩ : FinProbVectR) ⊗ₘ randomGate)) ≫
          FinProbVectR.ofDet xorGate := (Category.assoc _ _ _).symm
    _ = ((λ_ (⟨1⟩ : FinProbVectR)).inv ≫ (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
          (β_ (⟨1⟩ : FinProbVectR) ⟨1⟩).hom) ≫
          FinProbVectR.ofDet xorGate := by rw [hbraid]
    _ = (λ_ (⟨1⟩ : FinProbVectR)).inv ≫ (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
          ((β_ (⟨1⟩ : FinProbVectR) ⟨1⟩).hom ≫ FinProbVectR.ofDet xorGate) := by
          simp only [Category.assoc]
    _ = (λ_ (⟨1⟩ : FinProbVectR)).inv ≫ (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
          FinProbVectR.ofDet xorGate := by rw [hcomm]
    _ = FinProbVectR.ofDet eraseGate ≫ randomGate := cut_rule_left

/-- Exact matrix entries of $W_\wedge (\ket{0} \otimes I) =
\begin{bmatrix} 1 & 0 \\ 1/2 & 1/2 \end{bmatrix}$ (`main.tex:411-417`). -/
theorem and_random_mat (ω α : BitString 1) :
    ((λ_ (⟨1⟩ : FinProbVectR)).inv ≫ (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
        FinProbVectR.ofDet andGate).mat ω α =
      if ω 0 = false then (if α 0 = false then 1 else 0) else (1 / 2 : ℝ) := by
  rw [random_tensor_id_comp_gate_mat, andGate_mat]
  have h0 : (bitAppend (0 : BitString 1) α) 0 = false := by
    simp [bitAppend_apply, Bool.zero_eq_false]
  have h1 : (bitAppend (0 : BitString 1) α) 1 = α 0 := by
    simp [bitAppend_apply]
  rw [h0, h1]
  cases ω 0 <;> cases α 0 <;> norm_num

/-- **Failure of the cut rule for AND** (`main.tex:406-417`):
$W_\wedge (\ket{0} \otimes I) \neq \ket{0} \bra{0}$. -/
theorem and_cut_rule_ne :
    (λ_ (⟨1⟩ : FinProbVectR)).inv ≫ (randomGate ⊗ₘ 𝟙 (⟨1⟩ : FinProbVectR)) ≫
        FinProbVectR.ofDet andGate ≠
      FinProbVectR.ofDet eraseGate ≫ randomGate := by
  intro h
  have h10 := congrFun (congrFun (congrArg FinProbVectR.Hom.mat h) (fun _ ↦ true)) (fun _ ↦ false)
  rw [and_random_mat] at h10
  have hrhs :
      (FinProbVectR.ofDet eraseGate ≫ randomGate).mat (fun _ ↦ true) (fun _ ↦ false) = 0 := by
    rw [FinProbVectR.comp_mat, Matrix.mul_apply, FinProbVectR.ofDet_mat]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    simp [randomGate_mat]
  rw [hrhs] at h10
  norm_num at h10

end Papers.arxiv_2303_00580
