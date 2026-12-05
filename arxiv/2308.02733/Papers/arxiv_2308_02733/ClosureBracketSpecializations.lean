module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02733.ClosurePoissonBracket
public import Papers.arxiv_2308_02733.MomentClosureDynamics
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Closure Poisson Bracket Specializations ($m_0 = 0, 1, 2$) and Collective Hamiltonians

This module formalizes the $m_0 = 0, 1, 2$ specializations of the direct-sum closure Poisson
bracket (`\eqref{bracket:m0}`, `\eqref{bracket:m1}`, `\eqref{m2_bracket}`) from Section 4
(`arXiv:2308.02733v1`), together with the Section 5 derivations of the centered evolution
equations from $\mathcal{H}_0, \mathcal{H}_1, \mathcal{H}_2$ via integration by parts. All
theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».vecToComoment`, `Papers.«arxiv-2308.02733».matToComoment`,
  `Papers.«arxiv-2308.02733».vecToMoment`, `Papers.«arxiv-2308.02733».matToMoment`,
  `Papers.«arxiv-2308.02733».momentVec1`, `Papers.«arxiv-2308.02733».comomentVec1`,
  `Papers.«arxiv-2308.02733».momentVec2`, `Papers.«arxiv-2308.02733».comomentVec2`.
* `Papers.«arxiv-2308.02733».closurePoissonBracketDual_m0`,
  `Papers.«arxiv-2308.02733».closurePoissonBracketSmooth_m0`,
  `Papers.«arxiv-2308.02733».closurePoissonBracketSmooth_m1`,
  `Papers.«arxiv-2308.02733».m2_liePoisson_integrand_eq`,
  `Papers.«arxiv-2308.02733».closurePoissonBracketSmooth_m2`.
* `Papers.«arxiv-2308.02733».m0_closureBracket_hamiltonian_eq`,
  `Papers.«arxiv-2308.02733».m1_hamiltonian_P0_variation_ibp`,
  `Papers.«arxiv-2308.02733».m1_closureBracket_hamiltonian_eq`,
  `Papers.«arxiv-2308.02733».m2_hamiltonian_S0_variation_ibp`,
  `Papers.«arxiv-2308.02733».m2_closureBracket_hamiltonian_eq`.

## Source correspondence

* Section 4 (`\label{sec:PB}`, lines 443–457): `\eqref{bracket:m0}`, `\eqref{bracket:m1}`,
  `\eqref{m2_bracket}`.
* Section 5 (lines 519–576): collective Hamiltonians $\mathcal{H}_0, \mathcal{H}_1, \mathcal{H}_2$.
-/

public section

namespace Papers.arxiv_2308_02733

open Finset Function MeasureTheory
open scoped ContDiff Manifold Topology

private theorem spatialDiv_eq {N : ℕ} (u : VecField N) (q : ConfigSpace N) :
    spatialDiv u q = ∑ i : Fin N, spatialPartial i (u i) q := rfl

private theorem tensorDiv2_eq {N : ℕ} (S : MatField N) (q : ConfigSpace N) (i : Fin N) :
    tensorDiv2 S q i = ∑ j : Fin N, spatialPartial j (fun x ↦ S j i x) q := rfl

private theorem functionalDerivPsi1_eq {N : ℕ} (m : ℝ) (ψ n : ScalarField N) (P₀ : VecField N)
    (q : ConfigSpace N) : functionalDerivPsi1 m ψ n P₀ q =
      m⁻¹ * spatialDiv (fun i x ↦ P₀ i x - n x * spatialPartial i ψ x) q := rfl

private theorem functionalDerivN1_eq {N : ℕ} (m e : ℝ) (Vhat : ScalarField N → ScalarField N)
    (ψ n : ScalarField N) (q : ConfigSpace N) : functionalDerivN1 m e Vhat ψ n q =
      (1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) + e * Vhat n q := rfl

private theorem functionalDerivP01_eq {N : ℕ} (m : ℝ) (ψ : ScalarField N) (i : Fin N)
    (q : ConfigSpace N) : functionalDerivP01 m ψ i q = -m⁻¹ * spatialPartial i ψ q := rfl

private theorem functionalDerivS02_eq {N : ℕ} (m : ℝ) (i j : Fin N) (q : ConfigSpace N) :
    functionalDerivS02 m i j q = if i = j then 1 / (2 * m) else 0 := rfl

private theorem differentiableAt_spatialPartial {N : ℕ} {f : ScalarField N} {q : ConfigSpace N}
    (hf : ContDiffAt ℝ 2 f q) (i : Fin N) : DifferentiableAt ℝ (spatialPartial i f) q :=
  let L : ((Fin N → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  L.differentiableAt.comp q ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)

private theorem sum_fin_one {N : ℕ} (f : (Fin 1 → Fin N) → ℝ) :
    (∑ idx : Fin 1 → Fin N, f idx) = ∑ i : Fin N, f (fun _ ↦ i) :=
  (Equiv.sum_comp (⟨fun i _ ↦ i, fun idx ↦ idx 0, fun _ ↦ rfl,
    fun _ ↦ funext fun a ↦ by rw [Fin.eq_zero a]⟩ : Fin N ≃ (Fin 1 → Fin N)) f).symm

private theorem sum_fin_two {N : ℕ} (f : (Fin 2 → Fin N) → ℝ) :
    (∑ idx : Fin 2 → Fin N, f idx) = ∑ i : Fin N, ∑ j : Fin N, f ![i, j] := by
  let e : Fin N × Fin N ≃ (Fin 2 → Fin N) :=
    ⟨fun p ↦ ![p.1, p.2], fun idx ↦ (idx 0, idx 1), fun _ ↦ rfl,
      fun idx ↦ funext fun a ↦ by fin_cases a <;> rfl⟩
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]; rfl

private theorem sum_Icc_one_one (f : Finset.Icc 1 1 → ℝ) :
    (∑ k : Finset.Icc 1 1, f k) = f ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ :=
  Fintype.sum_eq_single (⟨1, by simp⟩ : Finset.Icc 1 1) fun k hk ↦
    False.elim (hk (Subtype.ext (by have := Finset.mem_Icc.mp k.2; change k.1 = 1; omega)))

private theorem sum_Icc_one_two (f : Finset.Icc 1 2 → ℝ) :
    (∑ k : Finset.Icc 1 2, f k) =
      f ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ +
        f ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ := by
  let e : Fin 2 ≃ Finset.Icc 1 2 :=
    ⟨![⟨1, by simp⟩, ⟨2, by simp⟩], fun k ↦ if k.1 = 1 then 0 else 1,
      fun a ↦ by fin_cases a <;> rfl, fun k ↦ by
        ext; have hk := Finset.mem_Icc.mp k.2; by_cases h1 : k.1 = 1 <;> simp [h1]; omega⟩
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl

private theorem sum_perm_fin_two (f : Equiv.Perm (Fin 2) → ℝ) :
    (∑ σ : Equiv.Perm (Fin 2), f σ) = f 1 + f (Equiv.swap 0 1) := by
  let e : Fin 2 ≃ Equiv.Perm (Fin 2) :=
    ⟨![1, Equiv.swap 0 1], fun σ ↦ if σ 0 = 0 then 0 else 1,
      fun a ↦ by fin_cases a <;> decide, fun σ ↦ by
        ext x; have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        by_cases h0 : σ 0 = 0
        · have h1 : σ 1 = 1 := by omega
          fin_cases x <;> simp [h0, h1]
        · have h0' : σ 0 = 1 := by omega
          have h1 : σ 1 = 0 := by omega
          fin_cases x <;> simp [h0', h1]⟩
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl

/-! ### Exact Specializations for $m_0 = 0, 1, 2$ (`\eqref{bracket:m0}`, `\eqref{bracket:m1}`,
`\eqref{m2_bracket}`) -/

private theorem isSymmetricTensor_mat {N : ℕ} {Q : MatField N} (hQ : IsSymmetricMat Q) :
    IsSymmetricTensor (fun (idx : Fin 2 → Fin N) q ↦ Q (idx 0) (idx 1) q) := fun σ idx ↦
  funext fun q ↦ by
    have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
    by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := by omega
      simp [Function.comp_apply, h0, h1]
    · have h0' : σ 0 = 1 := by omega
      have h1 : σ 1 = 0 := by omega
      simp only [Function.comp_apply, h0', h1]; exact hQ (idx 1) (idx 0) q

/-- View a smooth vector field $\bm{w}$ on $Q$ as a degree-$1$ smooth comoment in
$\mathcal{C}_1^1$. -/
def vecToComoment {N : ℕ} (w : VecField N) (hw : ∀ i, ContDiff ℝ ∞ (w i)) :
    SmoothComoment N 1 where
  val idx q := w (idx 0) q
  isSymmetric σ idx := by funext q; simp [Fin.eq_zero (σ 0)]
  smooth idx := hw (idx 0)

@[simp] theorem vecToComoment_apply {N : ℕ} (w : VecField N) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (idx : Fin 1 → Fin N) (q : ConfigSpace N) :
    vecToComoment w hw idx q = w (idx 0) q := by rfl

/-- View a symmetric smooth matrix field $\mathbb{Q}$ on $Q$ as a degree-$2$ smooth comoment in
$\mathcal{C}_2^2$. -/
def matToComoment {N : ℕ} (Q : MatField N) (hQ_sym : IsSymmetricMat Q)
    (hQ : ∀ i j, ContDiff ℝ ∞ (Q i j)) : SmoothComoment N 2 where
  val idx q := Q (idx 0) (idx 1) q
  isSymmetric := isSymmetricTensor_mat hQ_sym
  smooth idx := hQ (idx 0) (idx 1)

@[simp] theorem matToComoment_apply {N : ℕ} (Q : MatField N) (hQ_sym : IsSymmetricMat Q)
    (hQ : ∀ i j, ContDiff ℝ ∞ (Q i j)) (idx : Fin 2 → Fin N) (q : ConfigSpace N) :
    matToComoment Q hQ_sym hQ idx q = Q (idx 0) (idx 1) q := by rfl

/-- View a vector field $\bm{P}_0$ on $Q$ as a degree-$1$ fluid moment in $\mathcal{M}_1^1$. -/
def vecToMoment {N : ℕ} (P₀ : VecField N) : FluidMoment N 1 where
  val idx q := P₀ (idx 0) q
  isSymmetric σ idx := by funext q; simp [Fin.eq_zero (σ 0)]

@[simp] theorem vecToMoment_val {N : ℕ} (P₀ : VecField N) (idx : Fin 1 → Fin N)
    (q : ConfigSpace N) : (vecToMoment P₀).val idx q = P₀ (idx 0) q := by rfl

/-- View a symmetric matrix field $\mathbb{S}_0$ on $Q$ as a degree-$2$ fluid moment in
$\mathcal{M}_2^2$. -/
def matToMoment {N : ℕ} (S₀ : MatField N) (hS : IsSymmetricMat S₀) : FluidMoment N 2 where
  val idx q := S₀ (idx 0) (idx 1) q
  isSymmetric := isSymmetricTensor_mat hS

@[simp] theorem matToMoment_val {N : ℕ} (S₀ : MatField N) (hS : IsSymmetricMat S₀)
    (idx : Fin 2 → Fin N) (q : ConfigSpace N) :
    (matToMoment S₀ hS).val idx q = S₀ (idx 0) (idx 1) q := by rfl

private def castFluidMoment {N k m : ℕ} (h : k = m) (M : FluidMoment N k) : FluidMoment N m where
  val idx q := M.val (idx ∘ Fin.cast h) q
  isSymmetric σ idx := by
    funext q; simpa [Function.comp_def] using
      congrFun (M.isSymmetric ((Fin.castOrderIso h.symm).toEquiv.permCongr σ)
        (idx ∘ Fin.cast h)) q

/-- Construct the $m_0 = 1$ centered fluid moment vector $\bm{\mu} = (\bm{P}_0) \in
\mathcal{M}_1^1$. -/
def momentVec1 {N : ℕ} (P₀ : VecField N) : FluidMomentVec N 1 1 :=
  fun k ↦ castFluidMoment (by have hk := Finset.mem_Icc.mp k.2; omega : 1 = k.1)
    (vecToMoment P₀)

@[simp] theorem momentVec1_val {N : ℕ} (P₀ : VecField N) (k : Finset.Icc 1 1)
    (idx : Fin k.1 → Fin N) (q : ConfigSpace N) :
    (momentVec1 P₀ k).val idx q =
      P₀ (idx (Fin.cast (by have hk := Finset.mem_Icc.mp k.2; omega : 1 = k.1) 0)) q := by rfl

/-- Construct the $m_0 = 1$ fluid comoment vector $(\bm{w}) \in \mathcal{C}_1^1$. -/
def comomentVec1 {N : ℕ} (w : VecField N) (hw : ∀ i, ContDiff ℝ ∞ (w i)) :
    SmoothComomentVec N 1 1 where
  component k :=
    (vecToComoment w hw).castDeg (by have hk := Finset.mem_Icc.mp k.2; omega : 1 = k.1)

@[simp] theorem comomentVec1_apply {N : ℕ} (w : VecField N) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (idx : Fin 1 → Fin N) (q : ConfigSpace N) :
    comomentVec1 w hw ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ idx q = w (idx 0) q := by
  change ((vecToComoment w hw).castDeg rfl) idx q = _; simp

/-- Construct the $m_0 = 2$ centered fluid moment vector $\bm{\mu} = (\bm{P}_0, \mathbb{S}_0) \in
\mathcal{M}_1^2$. -/
def momentVec2 {N : ℕ} (P₀ : VecField N) (S₀ : MatField N) (hS : IsSymmetricMat S₀) :
    FluidMomentVec N 1 2 := fun k ↦
  if h1 : k.1 = 1 then castFluidMoment h1.symm (vecToMoment P₀)
  else castFluidMoment (by have hk := Finset.mem_Icc.mp k.2; omega : 2 = k.1) (matToMoment S₀ hS)

@[simp] theorem momentVec2_one_val {N : ℕ} (P₀ : VecField N) (S₀ : MatField N)
    (hS : IsSymmetricMat S₀) (idx : Fin 1 → Fin N) (q : ConfigSpace N) :
    (momentVec2 P₀ S₀ hS ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val idx q =
      P₀ (idx 0) q := by rfl

@[simp] theorem momentVec2_two_val {N : ℕ} (P₀ : VecField N) (S₀ : MatField N)
    (hS : IsSymmetricMat S₀) (idx : Fin 2 → Fin N) (q : ConfigSpace N) :
    (momentVec2 P₀ S₀ hS ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val idx q =
      S₀ (idx 0) (idx 1) q := by rfl

/-- Construct the $m_0 = 2$ fluid comoment vector $(\bm{w}, \mathbb{Q}) \in \mathcal{C}_1^2$. -/
def comomentVec2 {N : ℕ} (w : VecField N) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (Q : MatField N) (hQ_sym : IsSymmetricMat Q) (hQ : ∀ i j, ContDiff ℝ ∞ (Q i j)) :
    SmoothComomentVec N 1 2 where
  component k :=
    if h1 : k.1 = 1 then (vecToComoment w hw).castDeg h1.symm
    else (matToComoment Q hQ_sym hQ).castDeg (by have hk := Finset.mem_Icc.mp k.2; omega : 2 = k.1)

@[simp] theorem comomentVec2_one_apply {N : ℕ} (w : VecField N) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (Q : MatField N) (hQ_sym : IsSymmetricMat Q) (hQ : ∀ i j, ContDiff ℝ ∞ (Q i j))
    (idx : Fin 1 → Fin N) (q : ConfigSpace N) :
    comomentVec2 w hw Q hQ_sym hQ ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ idx q =
      w (idx 0) q := by change ((vecToComoment w hw).castDeg rfl) idx q = _; simp

@[simp] theorem comomentVec2_two_apply {N : ℕ} (w : VecField N) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (Q : MatField N) (hQ_sym : IsSymmetricMat Q) (hQ : ∀ i j, ContDiff ℝ ∞ (Q i j))
    (idx : Fin 2 → Fin N) (q : ConfigSpace N) :
    comomentVec2 w hw Q hQ_sym hQ ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ idx q =
      Q (idx 0) (idx 1) q := by
  change (if h1 : (2 : ℕ) = 1 then (vecToComoment w hw).castDeg h1.symm
    else (matToComoment Q hQ_sym hQ).castDeg rfl) idx q = _
  rw [dite_eq_right_iff.mpr (fun h ↦ False.elim ((by decide : ¬ (2 : ℕ) = 1) h))]; simp

/-- **Specialization $m_0 = 0$ (Eq. `\eqref{bracket:m0}`)**: in dual-pairing form,
$\{F, G\}_0 = \langle \delta F/\delta\psi, \delta G/\delta n \rangle -
\langle \delta G/\delta\psi, \delta F/\delta n \rangle$. -/
theorem closurePoissonBracketDual_m0 {N : ℕ} (μ : MomentDual N 1 0)
    (dψ₁ dψ₂ : Module.Dual ℝ (ConfigSpaceFunc N)) (dn₁ dn₂ : ConfigSpaceFunc N)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 0) :
    closurePoissonBracketDual μ dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ =
      canonicalBracket0Dual dψ₁ dn₁ dψ₂ dn₂ := by
  simp [closurePoissonBracketDual_apply, liePoissonMomentBracketDual_apply,
    Subsingleton.elim (comomentBracket 0 dμ₁ dμ₂) 0]

/-- **Specialization $m_0 = 0$ (Eq. `\eqref{bracket:m0}`)**: in smooth $L^2$ integral form,
$\{F, G\}_0 = \int_Q (\frac{\delta F}{\delta\psi} \frac{\delta G}{\delta n} -
\frac{\delta G}{\delta\psi} \frac{\delta F}{\delta n})\,dq$. -/
theorem closurePoissonBracketSmooth_m0 {N : ℕ} (μ : FluidMomentVec N 1 0)
    (dψ₁ dψ₂ : ScalarField N) (dn₁ dn₂ : ConfigSpaceFunc N)
    (dμ₁ dμ₂ : SmoothComomentVec N 1 0) :
    closurePoissonBracketSmooth μ dψ₁ dψ₂ dn₁ dn₂ dμ₁ dμ₂ =
      ∫ q : ConfigSpace N, (dψ₁ q * dn₂ q - dψ₂ q * dn₁ q) := by
  rw [closurePoissonBracketSmooth_apply, liePoissonMomentBracketSmooth_apply,
    Subsingleton.elim (comomentBracket 0 dμ₁ dμ₂) 0, momentComomentPairing_zero_right, add_zero,
    canonicalBracket0Smooth_apply]

private theorem schouten_one_one_apply {N : ℕ} (C₁ C₂ : SmoothComoment N 1)
    (w₁ w₂ : VecField N) (h₁ : ∀ a, C₁ a = w₁ (a 0)) (h₂ : ∀ a, C₂ a = w₂ (a 0))
    (idx : Fin 1 → Fin N) (q : ConfigSpace N) :
    (schoutenPairComoment le_rfl le_rfl C₁ C₂).val idx q =
      -(∑ I : Fin N,
        (w₁ I q * spatialPartial I (w₂ (idx 0)) q -
          w₂ I q * spatialPartial I (w₁ (idx 0)) q)) := by
  rw [schoutenPairComoment_apply, symmetrizeTensorField_apply, Fintype.sum_eq_single
    (1 : Equiv.Perm (Fin 1)) (fun σ hσ ↦ False.elim (hσ (Subsingleton.elim σ 1)))]
  have hid : (idx ∘ (1 : Equiv.Perm (Fin 1))) = idx := rfl
  have hl (p : 1 + (1 - 1) = 1 + 1 - 1) : splitIdxLeft (idx ∘ Fin.cast p) 0 = idx 0 := by
    rw [splitIdxLeft_apply]; exact congrArg idx (Fin.eq_zero _)
  have hr (p : 1 + (1 - 1) = 1 + 1 - 1) (I : Fin N) :
      snocCastIdx (le_rfl : 1 ≤ 1) (splitIdxRight (idx ∘ Fin.cast p)) I 0 = I := by
    rw [snocCastIdx_apply]; exact Fin.snoc_last _ _
  have hfac : ((1 + 1 - 1).factorial : ℝ)⁻¹ = 1 := by norm_num
  rw [hid, rawSchoutenPairField_apply]
  simp_rw [h₁, h₂, hl, hr, hfac, Nat.cast_one, one_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun I _ ↦ by ring

private theorem comomentBracket_m1_component {N : ℕ}
    (w₁ w₂ : VecField N) (hw₁ : ∀ i, ContDiff ℝ ∞ (w₁ i)) (hw₂ : ∀ i, ContDiff ℝ ∞ (w₂ i))
    (idx : Fin 1 → Fin N) (q : ConfigSpace N) :
    (comomentBracket 1 (comomentVec1 w₁ hw₁) (comomentVec1 w₂ hw₂)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩).val idx q =
      -(∑ I : Fin N,
        (w₁ I q * spatialPartial I (w₂ (idx 0)) q -
          w₂ I q * spatialPartial I (w₁ (idx 0)) q)) := by
  rw [comomentBracket_apply, SmoothComoment.sum_apply, sum_Icc_one_one]
  simp only [SmoothComoment.sum_apply, sum_Icc_one_one, ↓reduceDIte, SmoothComoment.castDeg_rfl]
  exact schouten_one_one_apply _ _ w₁ w₂
    (fun a ↦ funext fun x ↦ comomentVec1_apply w₁ hw₁ a x)
    (fun a ↦ funext fun x ↦ comomentVec1_apply w₂ hw₂ a x) idx q

/-- **Specialization $m_0 = 1$ (Eq. `\eqref{bracket:m1}`)**: with $\mu^1 = \bm{P}_0$,
$\{F, G\}_1 = \int (\frac{\delta F}{\delta\psi}\frac{\delta G}{\delta n} -
\frac{\delta G}{\delta\psi}\frac{\delta F}{\delta n})\,dq -
\int \bm{P}_0 \cdot (\bm{w}_1 \cdot \nabla\bm{w}_2 - \bm{w}_2 \cdot \nabla\bm{w}_1)\,dq$. -/
theorem closurePoissonBracketSmooth_m1 {N : ℕ} (P₀ w₁ w₂ : VecField N)
    (hw₁ : ∀ i, ContDiff ℝ ∞ (w₁ i)) (hw₂ : ∀ i, ContDiff ℝ ∞ (w₂ i))
    (dψ₁ dψ₂ : ScalarField N) (dn₁ dn₂ : ConfigSpaceFunc N) :
    closurePoissonBracketSmooth (momentVec1 P₀) dψ₁ dψ₂ dn₁ dn₂
        (comomentVec1 w₁ hw₁) (comomentVec1 w₂ hw₂) =
      (∫ q : ConfigSpace N, (dψ₁ q * dn₂ q - dψ₂ q * dn₁ q)) -
        ∫ q : ConfigSpace N, ∑ i : Fin N, P₀ i q *
          (∑ I : Fin N, (w₁ I q * spatialPartial I (w₂ i) q -
            w₂ I q * spatialPartial I (w₁ i) q)) := by
  rw [closurePoissonBracketSmooth_apply, canonicalBracket0Smooth_apply,
    liePoissonMomentBracketSmooth_apply, momentComomentPairing_apply, sum_Icc_one_one,
    sub_eq_add_neg]
  congr 1
  rw [show (fun q : ConfigSpace N ↦ tensorContraction (momentVec1 P₀ ⟨1, by simp⟩).val
      (comomentBracket 1 (comomentVec1 w₁ hw₁) (comomentVec1 w₂ hw₂) ⟨1, by simp⟩).val q) =
      fun q : ConfigSpace N ↦ -(∑ i : Fin N, P₀ i q * (∑ I : Fin N,
        (w₁ I q * spatialPartial I (w₂ i) q - w₂ I q * spatialPartial I (w₁ i) q))) from
      funext fun q ↦ by
        rw [tensorContraction_eq, sum_fin_one]
        simp_rw [momentVec1_val, comomentBracket_m1_component, mul_neg, Finset.sum_neg_distrib],
    integral_neg]

private theorem comomentBracket_m2_one_component {N : ℕ}
    (w₁ w₂ : VecField N) (hw₁ : ∀ i, ContDiff ℝ ∞ (w₁ i)) (hw₂ : ∀ i, ContDiff ℝ ∞ (w₂ i))
    (Q₁ Q₂ : MatField N) (hQ₁_sym : IsSymmetricMat Q₁) (hQ₂_sym : IsSymmetricMat Q₂)
    (hQ₁ : ∀ i j, ContDiff ℝ ∞ (Q₁ i j)) (hQ₂ : ∀ i j, ContDiff ℝ ∞ (Q₂ i j))
    (idx : Fin 1 → Fin N) (q : ConfigSpace N) :
    (comomentBracket 2 (comomentVec2 w₁ hw₁ Q₁ hQ₁_sym hQ₁)
        (comomentVec2 w₂ hw₂ Q₂ hQ₂_sym hQ₂)
        ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val idx q =
      -(∑ I : Fin N,
        (w₁ I q * spatialPartial I (w₂ (idx 0)) q -
          w₂ I q * spatialPartial I (w₁ (idx 0)) q)) := by
  change comomentBracket 2 (comomentVec2 w₁ hw₁ Q₁ hQ₁_sym hQ₁)
    (comomentVec2 w₂ hw₂ Q₂ hQ₂_sym hQ₂) ⟨1, by simp⟩ idx q = _
  rw [comomentBracket_apply, SmoothComoment.sum_apply, sum_Icc_one_two]
  simp only [SmoothComoment.sum_apply, sum_Icc_one_two]
  have h12 : ¬ ((1 : ℕ) + 2 - 1 = 1) := by decide
  have h22 : ¬ ((2 : ℕ) + 2 - 1 = 1) := by decide
  simp only [h12, h22, ↓reduceDIte, SmoothComoment.zero_apply, add_zero,
    SmoothComoment.castDeg_rfl]
  exact schouten_one_one_apply _ _ w₁ w₂
    (fun a ↦ funext fun x ↦ comomentVec2_one_apply w₁ hw₁ Q₁ hQ₁_sym hQ₁ a x)
    (fun a ↦ funext fun x ↦ comomentVec2_one_apply w₂ hw₂ Q₂ hQ₂_sym hQ₂ a x) idx q

private theorem rawSchouten_one_two_apply {N : ℕ} (w : VecField N) (Q : MatField N)
    (C₁ : SmoothComoment N 1) (C₂ : SmoothComoment N 2)
    (h₁ : ∀ a, C₁ a = w (a 0)) (h₂ : ∀ a, C₂ a = Q (a 0) (a 1))
    (a b : Fin N) (q : ConfigSpace N) :
    rawSchoutenPairField (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) C₁ C₂ ![a, b] q =
      2 * (∑ I : Fin N, Q b I q * spatialPartial I (w a) q) -
        ∑ I : Fin N, w I q * spatialPartial I (Q a b) q := by
  have hl1 (p : 1 + (2 - 1) = 1 + 2 - 1) : splitIdxLeft (![a, b] ∘ Fin.cast p) 0 = a := by
    rw [splitIdxLeft_apply]; rfl
  have hr20 (p : 1 + (2 - 1) = 1 + 2 - 1) (I : Fin N) :
      snocCastIdx (by omega : 1 ≤ 2) (splitIdxRight (![a, b] ∘ Fin.cast p)) I 0 = b := by
    rw [snocCastIdx_apply, show Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ 2)).symm 0 =
      Fin.castSucc 0 from Fin.ext rfl, Fin.snoc_castSucc, splitIdxRight_apply]; rfl
  have hr21 (p : 1 + (2 - 1) = 1 + 2 - 1) (I : Fin N) :
      snocCastIdx (by omega : 1 ≤ 2) (splitIdxRight (![a, b] ∘ Fin.cast p)) I 1 = I := by
    rw [snocCastIdx_apply]; exact Fin.snoc_last _ _
  have hl20 (p : 2 + (1 - 1) = 1 + 2 - 1) : splitIdxLeft (![a, b] ∘ Fin.cast p) 0 = a := by
    rw [splitIdxLeft_apply]; rfl
  have hl21 (p : 2 + (1 - 1) = 1 + 2 - 1) : splitIdxLeft (![a, b] ∘ Fin.cast p) 1 = b := by
    rw [splitIdxLeft_apply]; rfl
  have hr1 (p : 2 + (1 - 1) = 1 + 2 - 1) (I : Fin N) :
      snocCastIdx (by omega : 1 ≤ 1) (splitIdxRight (![a, b] ∘ Fin.cast p)) I 0 = I := by
    rw [snocCastIdx_apply]; exact Fin.snoc_last _ _
  rw [rawSchoutenPairField_apply]
  simp_rw [h₁, h₂, hl1, hr20, hr21, hl20, hl21, hr1, Nat.cast_one, one_mul, Nat.cast_ofNat,
    mul_comm (spatialPartial _ _ q) _]

private theorem rawSchouten_two_one_apply {N : ℕ} (Q : MatField N) (w : VecField N)
    (C₁ : SmoothComoment N 2) (C₂ : SmoothComoment N 1)
    (h₁ : ∀ a, C₁ a = Q (a 0) (a 1)) (h₂ : ∀ a, C₂ a = w (a 0))
    (a b : Fin N) (q : ConfigSpace N) :
    rawSchoutenPairField (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) C₁ C₂ ![a, b] q =
      (∑ I : Fin N, w I q * spatialPartial I (Q a b) q) -
        2 * (∑ I : Fin N, Q b I q * spatialPartial I (w a) q) := by
  have hskew :
      rawSchoutenPairField (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) C₁ C₂ ![a, b] q =
        -rawSchoutenPairField (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) C₂ C₁ ![a, b] q := by
    rw [rawSchoutenPairField_apply, rawSchoutenPairField_apply]; ring
  rw [hskew, rawSchouten_one_two_apply w Q C₂ C₁ h₂ h₁ a b q]; ring

private theorem comomentBracket_m2_two_component {N : ℕ}
    (w₁ w₂ : VecField N) (hw₁ : ∀ i, ContDiff ℝ ∞ (w₁ i)) (hw₂ : ∀ i, ContDiff ℝ ∞ (w₂ i))
    (Q₁ Q₂ : MatField N) (hQ₁_sym : IsSymmetricMat Q₁) (hQ₂_sym : IsSymmetricMat Q₂)
    (hQ₁ : ∀ i j, ContDiff ℝ ∞ (Q₁ i j)) (hQ₂ : ∀ i j, ContDiff ℝ ∞ (Q₂ i j))
    (i j : Fin N) (q : ConfigSpace N) :
    (comomentBracket 2 (comomentVec2 w₁ hw₁ Q₁ hQ₁_sym hQ₁)
        (comomentVec2 w₂ hw₂ Q₂ hQ₂_sym hQ₂)
        ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).val ![i, j] q =
      -(∑ I : Fin N, (w₁ I q * spatialPartial I (Q₂ i j) q -
          w₂ I q * spatialPartial I (Q₁ i j) q)) -
        dyadSymm (fun a b x ↦ ∑ I : Fin N,
          (Q₁ a I x * spatialPartial I (w₂ b) x -
            Q₂ a I x * spatialPartial I (w₁ b) x)) i j q := by
  let C₁ := comomentVec2 w₁ hw₁ Q₁ hQ₁_sym hQ₁
  let C₂ := comomentVec2 w₂ hw₂ Q₂ hQ₂_sym hQ₂
  change comomentBracket 2 C₁ C₂ ⟨2, by simp⟩ ![i, j] q = _
  rw [comomentBracket_apply, SmoothComoment.sum_apply, sum_Icc_one_two]
  simp only [SmoothComoment.sum_apply, sum_Icc_one_two]
  have h11 : ¬ ((1 : ℕ) + 1 - 1 = 2) := by decide
  have h22 : ¬ ((2 : ℕ) + 2 - 1 = 2) := by decide
  simp only [h11, h22, ↓reduceDIte, SmoothComoment.zero_apply, zero_add, add_zero,
    SmoothComoment.castDeg_rfl, schoutenPairComoment_apply, symmetrizeTensorField_apply]
  rw [sum_perm_fin_two, sum_perm_fin_two]
  have hc₁₁ (a : Fin 1 → Fin N) : C₁ ⟨1, by simp⟩ a = w₁ (a 0) :=
    funext fun x ↦ comomentVec2_one_apply w₁ hw₁ Q₁ hQ₁_sym hQ₁ a x
  have hc₂₁ (a : Fin 1 → Fin N) : C₂ ⟨1, by simp⟩ a = w₂ (a 0) :=
    funext fun x ↦ comomentVec2_one_apply w₂ hw₂ Q₂ hQ₂_sym hQ₂ a x
  have hc₁₂ (a : Fin 2 → Fin N) : C₁ ⟨2, by simp⟩ a = Q₁ (a 0) (a 1) :=
    funext fun x ↦ comomentVec2_two_apply w₁ hw₁ Q₁ hQ₁_sym hQ₁ a x
  have hc₂₂ (a : Fin 2 → Fin N) : C₂ ⟨2, by simp⟩ a = Q₂ (a 0) (a 1) :=
    funext fun x ↦ comomentVec2_two_apply w₂ hw₂ Q₂ hQ₂_sym hQ₂ a x
  have h1 : (![i, j] ∘ (1 : Equiv.Perm (Fin 2))) = ![i, j] := funext fun a ↦ by fin_cases a <;> rfl
  have hsw : (![i, j] ∘ Equiv.swap 0 1) = ![j, i] := funext fun a ↦ by fin_cases a <;> rfl
  rw [h1, hsw, rawSchouten_one_two_apply w₁ Q₂ _ _ hc₁₁ hc₂₂ i j q,
    rawSchouten_one_two_apply w₁ Q₂ _ _ hc₁₁ hc₂₂ j i q,
    rawSchouten_two_one_apply Q₁ w₂ _ _ hc₁₂ hc₂₁ i j q,
    rawSchouten_two_one_apply Q₁ w₂ _ _ hc₁₂ hc₂₁ j i q,
    funext fun x ↦ hQ₁_sym j i x, funext fun x ↦ hQ₂_sym j i x,
    show ((Nat.factorial 2 : ℝ)⁻¹) = (2⁻¹ : ℝ) from by norm_num, dyadSymm_apply]
  simp only [Finset.sum_sub_distrib]; ring

/-- Pointwise integrand identity for the $m_0 = 2$ Lie-Poisson pairing (Eq. `\eqref{m2_bracket}`),
requiring no global integrability hypotheses. -/
theorem m2_liePoisson_integrand_eq {N : ℕ}
    (P₀ w₁ w₂ : VecField N) (hw₁ : ∀ i, ContDiff ℝ ∞ (w₁ i)) (hw₂ : ∀ i, ContDiff ℝ ∞ (w₂ i))
    (S₀ Q₁ Q₂ : MatField N) (hS : IsSymmetricMat S₀)
    (hQ₁_sym : IsSymmetricMat Q₁) (hQ₂_sym : IsSymmetricMat Q₂)
    (hQ₁ : ∀ i j, ContDiff ℝ ∞ (Q₁ i j)) (hQ₂ : ∀ i j, ContDiff ℝ ∞ (Q₂ i j))
    (q : ConfigSpace N) :
    momentComomentPairingIntegrand (momentVec2 P₀ S₀ hS)
        (comomentBracket 2 (comomentVec2 w₁ hw₁ Q₁ hQ₁_sym hQ₁)
          (comomentVec2 w₂ hw₂ Q₂ hQ₂_sym hQ₂)).toFluidComomentVec q =
      -(∑ i : Fin N, P₀ i q *
          (∑ I : Fin N, (w₁ I q * spatialPartial I (w₂ i) q -
            w₂ I q * spatialPartial I (w₁ i) q))) -
        (∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
          (∑ I : Fin N, (w₁ I q * spatialPartial I (Q₂ i j) q -
            w₂ I q * spatialPartial I (Q₁ i j) q))) -
        (∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
          dyadSymm (fun a b x ↦ ∑ I : Fin N,
            (Q₁ a I x * spatialPartial I (w₂ b) x -
              Q₂ a I x * spatialPartial I (w₁ b) x)) i j q) := by
  rw [momentComomentPairingIntegrand_eq, sum_Icc_one_two]
  simp only [SmoothComomentVec.toFluidComomentVec_val, tensorContraction_eq]
  rw [sum_fin_one, sum_fin_two]
  simp only [momentVec2_one_val, momentVec2_two_val, Matrix.cons_val_one, Matrix.cons_val_zero,
    comomentBracket_m2_one_component, comomentBracket_m2_two_component, mul_sub, mul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- **Specialization $m_0 = 2$ (Eq. `\eqref{m2_bracket}`)**: with $\mu^1 = \bm{P}_0$ and
symmetric $\mu^2 = \mathbb{S}_0$, $\{F, G\}_2$ reduces to the canonical $0$-bracket plus the
$\bm{P}_0$ advection integral and the two $\mathbb{S}_0$-contraction integrals involving
`dyadSymm` $A_s = A + A^T$. -/
theorem closurePoissonBracketSmooth_m2 {N : ℕ}
    (P₀ w₁ w₂ : VecField N) (hw₁ : ∀ i, ContDiff ℝ ∞ (w₁ i)) (hw₂ : ∀ i, ContDiff ℝ ∞ (w₂ i))
    (S₀ Q₁ Q₂ : MatField N) (hS : IsSymmetricMat S₀)
    (hQ₁_sym : IsSymmetricMat Q₁) (hQ₂_sym : IsSymmetricMat Q₂)
    (hQ₁ : ∀ i j, ContDiff ℝ ∞ (Q₁ i j)) (hQ₂ : ∀ i j, ContDiff ℝ ∞ (Q₂ i j))
    (dψ₁ dψ₂ : ScalarField N) (dn₁ dn₂ : ConfigSpaceFunc N)
    (hInt1 : Integrable (fun q : ConfigSpace N ↦ ∑ i : Fin N, P₀ i q *
      (∑ I : Fin N, (w₁ I q * spatialPartial I (w₂ i) q -
        w₂ I q * spatialPartial I (w₁ i) q))))
    (hInt2 : Integrable (fun q : ConfigSpace N ↦ ∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
      (∑ I : Fin N, (w₁ I q * spatialPartial I (Q₂ i j) q -
        w₂ I q * spatialPartial I (Q₁ i j) q))))
    (hInt3 : Integrable (fun q : ConfigSpace N ↦ ∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
      dyadSymm (fun a b x ↦ ∑ I : Fin N,
        (Q₁ a I x * spatialPartial I (w₂ b) x -
          Q₂ a I x * spatialPartial I (w₁ b) x)) i j q)) :
    closurePoissonBracketSmooth (momentVec2 P₀ S₀ hS) dψ₁ dψ₂ dn₁ dn₂
        (comomentVec2 w₁ hw₁ Q₁ hQ₁_sym hQ₁) (comomentVec2 w₂ hw₂ Q₂ hQ₂_sym hQ₂) =
      (∫ q : ConfigSpace N, (dψ₁ q * dn₂ q - dψ₂ q * dn₁ q)) -
        (∫ q : ConfigSpace N, ∑ i : Fin N, P₀ i q *
          (∑ I : Fin N, (w₁ I q * spatialPartial I (w₂ i) q -
            w₂ I q * spatialPartial I (w₁ i) q))) -
        (∫ q : ConfigSpace N, ∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
          (∑ I : Fin N, (w₁ I q * spatialPartial I (Q₂ i j) q -
            w₂ I q * spatialPartial I (Q₁ i j) q))) -
        (∫ q : ConfigSpace N, ∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
          dyadSymm (fun a b x ↦ ∑ I : Fin N,
            (Q₁ a I x * spatialPartial I (w₂ b) x -
              Q₂ a I x * spatialPartial I (w₁ b) x)) i j q) := by
  let C₁ := comomentVec2 w₁ hw₁ Q₁ hQ₁_sym hQ₁
  let C₂ := comomentVec2 w₂ hw₂ Q₂ hQ₂_sym hQ₂
  let T₁ : ScalarField N := fun q ↦ ∑ i : Fin N, P₀ i q *
    (∑ I : Fin N, (w₁ I q * spatialPartial I (w₂ i) q - w₂ I q * spatialPartial I (w₁ i) q))
  let T₂ : ScalarField N := fun q ↦ ∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
    (∑ I : Fin N, (w₁ I q * spatialPartial I (Q₂ i j) q - w₂ I q * spatialPartial I (Q₁ i j) q))
  let T₃ : ScalarField N := fun q ↦ ∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
    dyadSymm (fun a b x ↦ ∑ I : Fin N,
      (Q₁ a I x * spatialPartial I (w₂ b) x - Q₂ a I x * spatialPartial I (w₁ b) x)) i j q
  have hInt_k (k : Finset.Icc 1 2) : Integrable
      (tensorContraction (momentVec2 P₀ S₀ hS k).val (comomentBracket 2 C₁ C₂ k).val) := by
    obtain ⟨k', hk'⟩ := k; have hk := Finset.mem_Icc.mp hk'
    rcases (by omega : k' = 1 ∨ k' = 2) with rfl | rfl
    · rw [show tensorContraction (momentVec2 P₀ S₀ hS ⟨1, hk'⟩).val
          (comomentBracket 2 C₁ C₂ ⟨1, hk'⟩).val = fun q ↦ -T₁ q from funext fun q ↦ by
        rw [tensorContraction_eq, sum_fin_one]
        simp only [C₁, C₂, T₁, momentVec2_one_val, comomentBracket_m2_one_component, mul_neg,
          Finset.sum_neg_distrib]]; exact hInt1.neg
    · rw [show tensorContraction (momentVec2 P₀ S₀ hS ⟨2, hk'⟩).val
          (comomentBracket 2 C₁ C₂ ⟨2, hk'⟩).val = fun q ↦ -T₂ q - T₃ q from funext fun q ↦ by
        rw [tensorContraction_eq, sum_fin_two]
        simp only [C₁, C₂, T₂, T₃, momentVec2_two_val, Matrix.cons_val_one, Matrix.cons_val_zero,
          comomentBracket_m2_two_component, mul_sub, mul_neg, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib]]; exact hInt2.neg.sub hInt3
  have hPair : momentComomentPairing (momentVec2 P₀ S₀ hS) (comomentBracket 2 C₁ C₂) =
      -(∫ q : ConfigSpace N, T₁ q) - (∫ q : ConfigSpace N, T₂ q) -
        (∫ q : ConfigSpace N, T₃ q) := by
    rw [momentComomentPairing_eq_integral_integrand _ _ hInt_k,
      show (fun q ↦ momentComomentPairingIntegrand (momentVec2 P₀ S₀ hS)
          (comomentBracket 2 C₁ C₂).toFluidComomentVec q) = fun q ↦ -T₁ q - T₂ q - T₃ q from
        funext fun q ↦ m2_liePoisson_integrand_eq P₀ w₁ w₂ hw₁ hw₂ S₀ Q₁ Q₂ hS hQ₁_sym hQ₂_sym
          hQ₁ hQ₂ q,
      integral_sub (f := fun q ↦ -T₁ q - T₂ q) (g := T₃) (hInt1.neg.sub hInt2) hInt3,
      integral_sub (f := fun q ↦ -T₁ q) (g := T₂) hInt1.neg hInt2, integral_neg]
  rw [closurePoissonBracketSmooth_apply, canonicalBracket0Smooth_apply,
    liePoissonMomentBracketSmooth_apply, hPair]; ring

/-! ### Collective Hamiltonians $\mathcal{H}_0, \mathcal{H}_1, \mathcal{H}_2$ and Centered EOMs -/

/-- **Collective Hamiltonian bracket relation for $m_0 = 0$**: evaluating `{F, H₀}_0` using the
variational derivatives `functionalDerivPsi0` and `functionalDerivN0` (lines 525, 529–530)
directly yields the time-evolution pairing $\int (\frac{\delta F}{\delta\psi}\partial_t\psi +
\partial_t n\,\frac{\delta F}{\delta n})\,dq$. -/
theorem m0_closureBracket_hamiltonian_eq {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N)
    (dψ_F : ScalarField N) (dn_F : ConfigSpaceFunc N)
    (dμ_F dμ_H : SmoothComomentVec N 1 0) (μ : FluidMomentVec N 1 0)
    (dn_H : ConfigSpaceFunc N)
    (hdn_H : ∀ q, dn_H q = functionalDerivN0 m e Vhat ψ n q) :
    closurePoissonBracketSmooth μ dψ_F (functionalDerivPsi0 m ψ n) dn_F dn_H dμ_F dμ_H =
      ∫ q : ConfigSpace N,
        (dψ_F q * ((1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) + e * Vhat n q) +
          (m⁻¹ * spatialDiv (fun i x ↦ n x * spatialPartial i ψ x) q) * dn_F q) := by
  have hN0 (q) : functionalDerivN0 m e Vhat ψ n q =
      (1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) + e * Vhat n q := rfl
  have hP0 (q) : functionalDerivPsi0 m ψ n q =
      -m⁻¹ * spatialDiv (fun i x ↦ n x * spatialPartial i ψ x) q := rfl
  rw [closurePoissonBracketSmooth_m0]; congr 1; funext q
  rw [hdn_H q, hN0 q, hP0 q]; ring

/-- Pointwise integration-by-parts identity for the $\bm{P}_0$ bracket term of $\mathcal{H}_1$
(and $\mathcal{H}_2$) with $\frac{\delta\mathcal{H}_1}{\delta\bm{P}_0} = -m^{-1}\nabla\psi =
\mathrm{functionalDerivP01}\;m\;\psi$: decomposing the $\bm{P}_0$ Lie-Poisson pairing into the
centered $\partial_t\bm{P}_0$ terms (line 550) minus an exact divergence. -/
theorem m1_hamiltonian_P0_variation_ibp {N : ℕ} (m : ℝ)
    (ψ : ScalarField N) (P₀ w₁ : VecField N) (q : ConfigSpace N)
    (hψ₂ : ContDiffAt ℝ 2 ψ q)
    (hP₀ : ∀ i, DifferentiableAt ℝ (P₀ i) q)
    (hw₁ : ∀ i, DifferentiableAt ℝ (w₁ i) q) :
    -(∑ i : Fin N, P₀ i q *
        (∑ I : Fin N, (w₁ I q * spatialPartial I (functionalDerivP01 m ψ i) q -
          functionalDerivP01 m ψ I q * spatialPartial I (w₁ i) q))) =
      (∑ i : Fin N, w₁ i q *
        (m⁻¹ * (∑ j : Fin N, P₀ j q * spatialPartial j (spatialPartial i ψ) q) +
          m⁻¹ * (∑ j : Fin N, spatialPartial j ψ q * spatialPartial j (P₀ i) q) +
          m⁻¹ * (∑ j : Fin N, spatialPartial j (spatialPartial j ψ) q) * P₀ i q)) -
        m⁻¹ * spatialDiv (fun I x ↦ (∑ i : Fin N, P₀ i x * w₁ i x) * spatialPartial I ψ x) q := by
  have hψ_diff := differentiableAt_spatialPartial hψ₂
  have hderivP01 (I i : Fin N) :
      spatialPartial I (functionalDerivP01 m ψ i) q =
        -m⁻¹ * spatialPartial I (spatialPartial i ψ) q :=
    spatialPartial_const_mul I (-m⁻¹) (hψ_diff i)
  have hdiv :
      spatialDiv (fun I x ↦ (∑ i : Fin N, P₀ i x * w₁ i x) * spatialPartial I ψ x) q =
        ∑ I : Fin N,
          ((∑ i : Fin N,
              (spatialPartial I (P₀ i) q * w₁ i q + P₀ i q * spatialPartial I (w₁ i) q)) *
              spatialPartial I ψ q +
            (∑ i : Fin N, P₀ i q * w₁ i q) * spatialPartial I (spatialPartial I ψ) q) := by
    rw [spatialDiv_eq]; refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hsum_d : DifferentiableAt ℝ (fun x ↦ ∑ i : Fin N, P₀ i x * w₁ i x) q :=
      DifferentiableAt.fun_sum fun i _ ↦ (hP₀ i).fun_mul (hw₁ i)
    rw [spatialPartial_mul I hsum_d (hψ_diff I),
      spatialPartial_finset_sum Finset.univ I (fun i _ ↦ (hP₀ i).fun_mul (hw₁ i))]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ spatialPartial_mul I (hP₀ i) (hw₁ i)
  rw [hdiv, ← sub_eq_zero]
  simp only [hderivP01, functionalDerivP01_eq, mul_sub, add_mul, mul_add,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i I ↦ P₀ i q * (w₁ I q * (-m⁻¹ *
      spatialPartial I (spatialPartial i ψ) q))),
    Finset.sum_comm (f := fun I i ↦ m⁻¹ * (spatialPartial I (P₀ i) q * w₁ i q *
      spatialPartial I ψ q)),
    Finset.sum_comm (f := fun I i ↦ m⁻¹ * (P₀ i q * spatialPartial I (w₁ i) q *
      spatialPartial I ψ q)),
    Finset.sum_comm (f := fun I i ↦ m⁻¹ * (P₀ i q * w₁ i q *
      spatialPartial I (spatialPartial I ψ) q))]
  simp only [sub_eq_add_neg, neg_add, ← Finset.sum_neg_distrib, add_assoc]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [spatialPartial_comm hψ₂ i j]; ring

/-- **Collective Hamiltonian bracket relation for $m_0 = 1$**: evaluating `{F, H₁}_1` using
`functionalDerivPsi1`, `functionalDerivN1`, and `functionalDerivP01` yields the centered
$m_0 = 1$ equations of motion (lines 548–550) after integration by parts. -/
theorem m1_closureBracket_hamiltonian_eq {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N) (P₀ w₁ : VecField N)
    (hψ : ContDiff ℝ ∞ ψ) (hw₁ : ∀ i, ContDiff ℝ ∞ (w₁ i))
    (hP₀ : ∀ i, Differentiable ℝ (P₀ i))
    (dψ_F : ScalarField N) (dn_F dn_H : ConfigSpaceFunc N)
    (hdn_H : ∀ q, dn_H q = functionalDerivN1 m e Vhat ψ n q)
    (hInt_can : Integrable (fun q : ConfigSpace N ↦
      dψ_F q * dn_H q - functionalDerivPsi1 m ψ n P₀ q * dn_F q))
    (hInt_p0 : Integrable (fun q : ConfigSpace N ↦ ∑ i : Fin N, w₁ i q *
      (m⁻¹ * (∑ j : Fin N, P₀ j q * spatialPartial j (spatialPartial i ψ) q) +
        m⁻¹ * (∑ j : Fin N, spatialPartial j ψ q * spatialPartial j (P₀ i) q) +
        m⁻¹ * (∑ j : Fin N, spatialPartial j (spatialPartial j ψ) q) * P₀ i q)))
    (hInt_div : Integrable (fun q : ConfigSpace N ↦
      m⁻¹ * spatialDiv (fun I x ↦ (∑ i : Fin N, P₀ i x * w₁ i x) * spatialPartial I ψ x) q))
    (hDiv0 : ∫ q : ConfigSpace N,
      spatialDiv (fun I x ↦ (∑ i : Fin N, P₀ i x * w₁ i x) * spatialPartial I ψ x) q = 0) :
    let hw₂ : ∀ i, ContDiff ℝ ∞ (functionalDerivP01 m ψ i) := fun i ↦
      contDiff_const.mul (contDiff_fderiv_const hψ (Pi.single i 1))
    closurePoissonBracketSmooth (momentVec1 P₀) dψ_F (functionalDerivPsi1 m ψ n P₀) dn_F dn_H
        (comomentVec1 w₁ hw₁) (comomentVec1 (functionalDerivP01 m ψ) hw₂) =
      ∫ q : ConfigSpace N,
        (dψ_F q * ((1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) + e * Vhat n q) +
          (-m⁻¹ * spatialDiv (fun i x ↦ P₀ i x - n x * spatialPartial i ψ x) q) * dn_F q +
          ∑ i : Fin N, w₁ i q *
            (m⁻¹ * (∑ j : Fin N, P₀ j q * spatialPartial j (spatialPartial i ψ) q) +
              m⁻¹ * (∑ j : Fin N, spatialPartial j ψ q * spatialPartial j (P₀ i) q) +
              m⁻¹ * (∑ j : Fin N, spatialPartial j (spatialPartial j ψ) q) * P₀ i q)) := by
  intro hw₂
  rw [closurePoissonBracketSmooth_m1, sub_eq_add_neg, ← integral_neg,
    funext fun q ↦ m1_hamiltonian_P0_variation_ibp m ψ P₀ w₁ q (hψ.contDiffAt.of_le (by simp))
      (fun i ↦ (hP₀ i) q) (fun i ↦ ((hw₁ i).differentiable (by simp)) q),
    integral_sub hInt_p0 hInt_div, integral_const_mul, hDiv0, mul_zero, sub_zero,
    ← integral_add hInt_can hInt_p0]
  congr 1; funext q
  rw [hdn_H q, functionalDerivN1_eq, functionalDerivPsi1_eq]; ring

private theorem sum_rot3 {N : ℕ} (f : Fin N → Fin N → Fin N → ℝ) :
    (∑ k : Fin N, ∑ i : Fin N, ∑ j : Fin N, f i j k) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, f i j k := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem sum_rev3 {N : ℕ} (f : Fin N → Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, f i j k) =
      ∑ k : Fin N, ∑ j : Fin N, ∑ i : Fin N, f i j k := by
  have hs (j : Fin N) : (∑ i : Fin N, ∑ k : Fin N, f i j k) = ∑ k : Fin N, ∑ i : Fin N, f i j k :=
    Finset.sum_comm
  rw [Finset.sum_comm]; simp_rw [hs]; exact Finset.sum_comm

/-- Pointwise integration-by-parts identity for the degree-$2$ ($\mathbb{S}_0$) bracket terms of
$\mathcal{H}_2$ with $\frac{\delta\mathcal{H}_2}{\delta\bm{P}_0} = -m^{-1}\nabla\psi$ and
$\frac{\delta\mathcal{H}_2}{\delta\mathbb{S}_0} = \frac{1}{2m}\eta$: decomposing the
$\mathbb{S}_0$ Lie-Poisson pairing into the $-m^{-1}(\nabla\cdot\mathbb{S}_0)\cdot\bm{w}_1$ term
of $\partial_t\bm{P}_0$ (line 574) and the centered $\partial_t\mathbb{S}_0$ terms (line 575)
plus exact divergences. -/
theorem m2_hamiltonian_S0_variation_ibp {N : ℕ} (m : ℝ)
    (ψ : ScalarField N) (w₁ : VecField N) (S₀ Q₁ : MatField N) (q : ConfigSpace N)
    (hS₀_sym : IsSymmetricMat S₀) (hQ₁_sym : IsSymmetricMat Q₁)
    (hψ₂ : ContDiffAt ℝ 2 ψ q)
    (hw₁ : ∀ i, DifferentiableAt ℝ (w₁ i) q)
    (hS₀ : ∀ i j, DifferentiableAt ℝ (fun x ↦ S₀ i j x) q)
    (hQ₁ : ∀ i j, DifferentiableAt ℝ (fun x ↦ Q₁ i j x) q) :
    -(∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
        (∑ I : Fin N, (w₁ I q * spatialPartial I (functionalDerivS02 m i j) q -
          functionalDerivP01 m ψ I q * spatialPartial I (Q₁ i j) q))) -
      (∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
        dyadSymm (fun a b x ↦ ∑ I : Fin N,
          (Q₁ a I x * spatialPartial I (functionalDerivP01 m ψ b) x -
            functionalDerivS02 m a I x * spatialPartial I (w₁ b) x)) i j q) =
      (∑ i : Fin N, w₁ i q * (-m⁻¹ * tensorDiv2 S₀ q i)) +
        (∑ i : Fin N, ∑ j : Fin N, Q₁ i j q *
          (m⁻¹ * (∑ k : Fin N, spatialPartial k ψ q * spatialPartial k (fun x ↦ S₀ i j x) q) +
            m⁻¹ * (∑ k : Fin N, spatialPartial k (spatialPartial i ψ) q * S₀ k j q) +
            m⁻¹ * (∑ k : Fin N, S₀ i k q * spatialPartial k (spatialPartial j ψ) q) +
            m⁻¹ * (∑ k : Fin N, spatialPartial k (spatialPartial k ψ) q) * S₀ i j q)) -
        m⁻¹ * spatialDiv (fun I x ↦ (∑ i : Fin N, ∑ j : Fin N, S₀ i j x * Q₁ i j x) *
          spatialPartial I ψ x) q +
        m⁻¹ * spatialDiv (fun j x ↦ ∑ i : Fin N, S₀ j i x * w₁ i x) q := by
  have hψ_diff := differentiableAt_spatialPartial hψ₂
  have hcomm (i j : Fin N) : spatialPartial j (spatialPartial i ψ) q =
      spatialPartial i (spatialPartial j ψ) q := spatialPartial_comm hψ₂ j i
  have hS02_const (I i j : Fin N) : spatialPartial I (functionalDerivS02 m i j) q = 0 :=
    spatialPartial_const I _ q
  have hderivP01 (I b : Fin N) :
      spatialPartial I (functionalDerivP01 m ψ b) q =
        -m⁻¹ * spatialPartial I (spatialPartial b ψ) q :=
    spatialPartial_const_mul I (-m⁻¹) (hψ_diff b)
  have hS02_sum (a b : Fin N) :
      (∑ I : Fin N, functionalDerivS02 m a I q * spatialPartial I (w₁ b) q) =
        (1 / (2 * m)) * spatialPartial a (w₁ b) q := by
    simp_rw [functionalDerivS02_eq]
    rw [Finset.sum_eq_single a (fun _ _ hI ↦ by simp [hI.symm])
      (fun ha ↦ False.elim (ha (Finset.mem_univ a))), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have htwo : 2 * (1 / (2 * m) : ℝ) = m⁻¹ := by by_cases hm : m = 0 <;> [simp [hm]; field_simp [hm]]
  let TdQ : ℝ := ∑ i, ∑ j, ∑ k, S₀ i j q * spatialPartial k ψ q * spatialPartial k (Q₁ i j) q
  let TQd2 : ℝ := ∑ i, ∑ j, ∑ k, S₀ i j q * Q₁ i k q * spatialPartial k (spatialPartial j ψ) q
  let TSw : ℝ := ∑ i, ∑ j, S₀ i j q * spatialPartial i (w₁ j) q
  let A : Fin N → Fin N → ℝ := fun a b ↦ ∑ I : Fin N,
    (Q₁ a I q * spatialPartial I (functionalDerivP01 m ψ b) q -
      functionalDerivS02 m a I q * spatialPartial I (w₁ b) q)
  have hL1 :
      -(∑ i, ∑ j, S₀ i j q * (∑ I, (w₁ I q * spatialPartial I (functionalDerivS02 m i j) q -
        functionalDerivP01 m ψ I q * spatialPartial I (Q₁ i j) q))) = -m⁻¹ * TdQ := by
    simp_rw [hS02_const, mul_zero, zero_sub, functionalDerivP01_eq, neg_mul, neg_neg]
    simp only [TdQ, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL2 :
      -(∑ i, ∑ j, S₀ i j q * dyadSymm (fun a b x ↦ ∑ I,
        (Q₁ a I x * spatialPartial I (functionalDerivP01 m ψ b) x -
          functionalDerivS02 m a I x * spatialPartial I (w₁ b) x)) i j q) =
        2 * m⁻¹ * TQd2 + m⁻¹ * TSw := by
    have hsym : (∑ i, ∑ j, S₀ i j q * (A i j + A j i)) = 2 * ∑ i, ∑ j, S₀ i j q * A i j := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j ↦ S₀ i j q * A j i)]; simp_rw [hS₀_sym _ _ q]; ring
    have hA : (∑ i, ∑ j, S₀ i j q * A i j) = -m⁻¹ * TQd2 - (1 / (2 * m)) * TSw := by
      simp only [A, Finset.sum_sub_distrib, hderivP01, hS02_sum, mul_sub, TQd2, TSw, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    change -(∑ i, ∑ j, S₀ i j q * (A i j + A j i)) = _
    rw [hsym, hA, show -(2 * (-m⁻¹ * TQd2 - 1 / (2 * m) * TSw)) =
      2 * m⁻¹ * TQd2 + (2 * (1 / (2 * m))) * TSw from by ring, htwo]
  let SQ : ScalarField N := fun x ↦ ∑ i : Fin N, ∑ j : Fin N, S₀ i j x * Q₁ i j x
  have hdivQ : spatialDiv (fun I x ↦ SQ x * spatialPartial I ψ x) q =
      (∑ k, ∑ i, ∑ j, spatialPartial k (fun x ↦ S₀ i j x) q * Q₁ i j q * spatialPartial k ψ q) +
        (∑ k, ∑ i, ∑ j, S₀ i j q * spatialPartial k (fun x ↦ Q₁ i j x) q * spatialPartial k ψ q) +
        (∑ k, ∑ i, ∑ j, S₀ i j q * Q₁ i j q * spatialPartial k (spatialPartial k ψ) q) := by
    rw [spatialDiv_eq]
    have hsum_d : DifferentiableAt ℝ SQ q := DifferentiableAt.fun_sum fun i _ ↦
      DifferentiableAt.fun_sum fun j _ ↦ (hS₀ i j).fun_mul (hQ₁ i j)
    have hterm (k : Fin N) : spatialPartial k (fun x ↦ SQ x * spatialPartial k ψ x) q =
        (∑ i, ∑ j, spatialPartial k (fun x ↦ S₀ i j x) q * Q₁ i j q * spatialPartial k ψ q) +
          (∑ i, ∑ j, S₀ i j q * spatialPartial k (fun x ↦ Q₁ i j x) q * spatialPartial k ψ q) +
          (∑ i, ∑ j, S₀ i j q * Q₁ i j q * spatialPartial k (spatialPartial k ψ) q) := by
      rw [spatialPartial_mul k hsum_d (hψ_diff k),
        spatialPartial_finset_sum Finset.univ k fun i _ ↦
          DifferentiableAt.fun_sum fun j _ ↦ (hS₀ i j).fun_mul (hQ₁ i j)]
      have hin (i : Fin N) : spatialPartial k (fun x ↦ ∑ j : Fin N, S₀ i j x * Q₁ i j x) q =
          ∑ j, (spatialPartial k (fun x ↦ S₀ i j x) q * Q₁ i j q +
            S₀ i j q * spatialPartial k (fun x ↦ Q₁ i j x) q) := by
        rw [spatialPartial_finset_sum Finset.univ k fun j _ ↦ (hS₀ i j).fun_mul (hQ₁ i j)]
        exact Finset.sum_congr rfl fun j _ ↦ spatialPartial_mul k (hS₀ i j) (hQ₁ i j)
      simp_rw [hin, Finset.sum_add_distrib]; rw [add_mul]; dsimp only [SQ]; simp_rw [Finset.sum_mul]
    simp_rw [hterm, Finset.sum_add_distrib]
  have hdivW : spatialDiv (fun j x ↦ ∑ i : Fin N, S₀ j i x * w₁ i x) q =
      (∑ j, ∑ i, spatialPartial j (fun x ↦ S₀ j i x) q * w₁ i q) +
        (∑ j, ∑ i, S₀ j i q * spatialPartial j (w₁ i) q) := by
    rw [spatialDiv_eq, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [spatialPartial_finset_sum Finset.univ j fun i _ ↦ (hS₀ j i).fun_mul (hw₁ i),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ spatialPartial_mul j (hS₀ j i) (hw₁ i)
  have hRw : (∑ i, w₁ i q * (-m⁻¹ * tensorDiv2 S₀ q i)) =
      -(m⁻¹ * ∑ j, ∑ i, spatialPartial j (fun x ↦ S₀ j i x) q * w₁ i q) := by
    rw [← sub_eq_zero, sub_neg_eq_add]; simp_rw [tensorDiv2_eq, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j ↦ w₁ i q * (-m⁻¹ * spatialPartial j (fun x ↦ S₀ j i x) q)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
  have hRQ1 : (∑ i, ∑ j, Q₁ i j q *
      (m⁻¹ * ∑ k, spatialPartial k ψ q * spatialPartial k (fun x ↦ S₀ i j x) q)) =
      m⁻¹ * ∑ k, ∑ i, ∑ j,
        spatialPartial k (fun x ↦ S₀ i j x) q * Q₁ i j q * spatialPartial k ψ q := by
    rw [← sub_eq_zero, sum_rot3]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by ring
  have hRQ4 : (∑ i, ∑ j, Q₁ i j q *
      (m⁻¹ * (∑ k, spatialPartial k (spatialPartial k ψ) q) * S₀ i j q)) =
      m⁻¹ * ∑ k, ∑ i, ∑ j, S₀ i j q * Q₁ i j q * spatialPartial k (spatialPartial k ψ) q := by
    rw [← sub_eq_zero, sum_rot3]; simp only [Finset.mul_sum, Finset.sum_mul]
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by ring
  have hRQ2 : (∑ i, ∑ j, Q₁ i j q *
      (m⁻¹ * ∑ k, spatialPartial k (spatialPartial i ψ) q * S₀ k j q)) = m⁻¹ * TQd2 := by
    simp_rw [Finset.mul_sum]
    rw [sum_rev3 (fun i j k ↦
        Q₁ i j q * (m⁻¹ * (spatialPartial k (spatialPartial i ψ) q * S₀ k j q))),
      Finset.sum_comm (f := fun k j ↦ ∑ i,
        Q₁ i j q * (m⁻¹ * (spatialPartial k (spatialPartial i ψ) q * S₀ k j q)))]
    simp only [TQd2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by rw [hQ₁_sym c a q, hS₀_sym b a q, hcomm c b]; ring
  have hRQ3 : (∑ i, ∑ j, Q₁ i j q *
      (m⁻¹ * ∑ k, S₀ i k q * spatialPartial k (spatialPartial j ψ) q)) = m⁻¹ * TQd2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm (f := fun j k ↦
      Q₁ i j q * (m⁻¹ * (S₀ i k q * spatialPartial k (spatialPartial j ψ) q)))]
    simp only [TQd2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by rw [hcomm c b]; ring
  have hDQ2 : m⁻¹ * (∑ k, ∑ i, ∑ j,
      S₀ i j q * spatialPartial k (fun x ↦ Q₁ i j x) q * spatialPartial k ψ q) = m⁻¹ * TdQ := by
    rw [sum_rot3]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hW2 : m⁻¹ * (∑ j, ∑ i, S₀ j i q * spatialPartial j (w₁ i) q) = m⁻¹ * TSw := rfl
  rw [hL1, sub_eq_add_neg, hL2]
  change _ = _ - m⁻¹ * spatialDiv (fun I x ↦ SQ x * spatialPartial I ψ x) q + _
  rw [hdivQ, hdivW]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc] at hRw hRQ1 hRQ2 hRQ3 hRQ4 hDQ2 hW2
  simp only [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  linarith [hRQ2, hRQ3, hDQ2, hRQ1, hRQ4, hRw, hW2]

/-- **Collective Hamiltonian bracket relation for $m_0 = 2$**: evaluating `{F, H₂}_2` using
`functionalDerivPsi1`, `functionalDerivN1`, `functionalDerivP01`, and `functionalDerivS02` yields
the centered $m_0 = 2$ equations of motion (lines 572–575, with $\bm{v} = -m^{-1}\nabla\psi$) after
integration by parts. -/
theorem m2_closureBracket_hamiltonian_eq {N : ℕ} (m e : ℝ)
    (Vhat : ScalarField N → ScalarField N) (ψ n : ScalarField N) (P₀ w₁ : VecField N)
    (S₀ Q₁ : MatField N) (hS : IsSymmetricMat S₀) (hQ₁_sym : IsSymmetricMat Q₁)
    (hψ : ContDiff ℝ ∞ ψ) (hw₁ : ∀ i, ContDiff ℝ ∞ (w₁ i))
    (hQ₁ : ∀ i j, ContDiff ℝ ∞ (Q₁ i j))
    (hP₀ : ∀ i, Differentiable ℝ (P₀ i))
    (hS₀ : ∀ i j, Differentiable ℝ (fun x ↦ S₀ i j x))
    (dψ_F : ScalarField N) (dn_F dn_H : ConfigSpaceFunc N)
    (hdn_H : ∀ q, dn_H q = functionalDerivN1 m e Vhat ψ n q)
    (hInt1 : Integrable (fun q : ConfigSpace N ↦ ∑ i : Fin N, P₀ i q *
      (∑ I : Fin N, (w₁ I q * spatialPartial I (functionalDerivP01 m ψ i) q -
        functionalDerivP01 m ψ I q * spatialPartial I (w₁ i) q))))
    (hInt2 : Integrable (fun q : ConfigSpace N ↦ ∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
      (∑ I : Fin N, (w₁ I q * spatialPartial I (functionalDerivS02 m i j) q -
        functionalDerivP01 m ψ I q * spatialPartial I (Q₁ i j) q))))
    (hInt3 : Integrable (fun q : ConfigSpace N ↦ ∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
      dyadSymm (fun a b x ↦ ∑ I : Fin N,
        (Q₁ a I x * spatialPartial I (functionalDerivP01 m ψ b) x -
          functionalDerivS02 m a I x * spatialPartial I (w₁ b) x)) i j q))
    (hInt_can : Integrable (fun q : ConfigSpace N ↦
      dψ_F q * dn_H q - functionalDerivPsi1 m ψ n P₀ q * dn_F q))
    (hInt_p0 : Integrable (fun q : ConfigSpace N ↦ ∑ i : Fin N, w₁ i q *
      (m⁻¹ * (∑ j : Fin N, P₀ j q * spatialPartial j (spatialPartial i ψ) q) +
        m⁻¹ * (∑ j : Fin N, spatialPartial j ψ q * spatialPartial j (P₀ i) q) +
        m⁻¹ * (∑ j : Fin N, spatialPartial j (spatialPartial j ψ) q) * P₀ i q)))
    (hInt_divP : Integrable (fun q : ConfigSpace N ↦
      m⁻¹ * spatialDiv (fun I x ↦ (∑ i : Fin N, P₀ i x * w₁ i x) * spatialPartial I ψ x) q))
    (hDivP0 : ∫ q : ConfigSpace N,
      spatialDiv (fun I x ↦ (∑ i : Fin N, P₀ i x * w₁ i x) * spatialPartial I ψ x) q = 0)
    (hInt_s0 : Integrable (fun q : ConfigSpace N ↦
      (∑ i : Fin N, w₁ i q * (-m⁻¹ * tensorDiv2 S₀ q i)) +
        ∑ i : Fin N, ∑ j : Fin N, Q₁ i j q *
          (m⁻¹ * (∑ k : Fin N, spatialPartial k ψ q * spatialPartial k (fun x ↦ S₀ i j x) q) +
            m⁻¹ * (∑ k : Fin N, spatialPartial k (spatialPartial i ψ) q * S₀ k j q) +
            m⁻¹ * (∑ k : Fin N, S₀ i k q * spatialPartial k (spatialPartial j ψ) q) +
            m⁻¹ * (∑ k : Fin N, spatialPartial k (spatialPartial k ψ) q) * S₀ i j q)))
    (hInt_divQ : Integrable (fun q : ConfigSpace N ↦
      m⁻¹ * spatialDiv (fun I x ↦
        (∑ i : Fin N, ∑ j : Fin N, S₀ i j x * Q₁ i j x) * spatialPartial I ψ x) q))
    (hDivQ0 : ∫ q : ConfigSpace N,
      spatialDiv (fun I x ↦
        (∑ i : Fin N, ∑ j : Fin N, S₀ i j x * Q₁ i j x) * spatialPartial I ψ x) q = 0)
    (hInt_divW : Integrable (fun q : ConfigSpace N ↦
      m⁻¹ * spatialDiv (fun j x ↦ ∑ i : Fin N, S₀ j i x * w₁ i x) q))
    (hDivW0 : ∫ q : ConfigSpace N,
      spatialDiv (fun j x ↦ ∑ i : Fin N, S₀ j i x * w₁ i x) q = 0) :
    let hw₂ : ∀ i, ContDiff ℝ ∞ (functionalDerivP01 m ψ i) := fun i ↦
      contDiff_const.mul (contDiff_fderiv_const hψ (Pi.single i 1))
    let hS02_sym : IsSymmetricMat (functionalDerivS02 m) := fun i j q ↦ by
      simp only [functionalDerivS02_eq, eq_comm]
    let hS02 : ∀ i j, ContDiff ℝ ∞ (functionalDerivS02 m i j) := fun _ _ ↦ contDiff_const
    closurePoissonBracketSmooth (momentVec2 P₀ S₀ hS) dψ_F (functionalDerivPsi1 m ψ n P₀) dn_F dn_H
        (comomentVec2 w₁ hw₁ Q₁ hQ₁_sym hQ₁)
        (comomentVec2 (functionalDerivP01 m ψ) hw₂ (functionalDerivS02 m) hS02_sym hS02) =
      ∫ q : ConfigSpace N,
        (dψ_F q * ((1 / (2 * m)) * (∑ i : Fin N, (spatialPartial i ψ q) ^ 2) + e * Vhat n q) +
          (-m⁻¹ * spatialDiv (fun i x ↦ P₀ i x - n x * spatialPartial i ψ x) q) * dn_F q +
          ∑ i : Fin N, w₁ i q *
            (m⁻¹ * (∑ j : Fin N, P₀ j q * spatialPartial j (spatialPartial i ψ) q) +
              m⁻¹ * (∑ j : Fin N, spatialPartial j ψ q * spatialPartial j (P₀ i) q) +
              m⁻¹ * (∑ j : Fin N, spatialPartial j (spatialPartial j ψ) q) * P₀ i q -
              m⁻¹ * tensorDiv2 S₀ q i) +
          ∑ i : Fin N, ∑ j : Fin N, Q₁ i j q *
            (m⁻¹ * (∑ k : Fin N, spatialPartial k ψ q * spatialPartial k (fun x ↦ S₀ i j x) q) +
              m⁻¹ * (∑ k : Fin N, spatialPartial k (spatialPartial i ψ) q * S₀ k j q) +
              m⁻¹ * (∑ k : Fin N, S₀ i k q * spatialPartial k (spatialPartial j ψ) q) +
              m⁻¹ * (∑ k : Fin N, spatialPartial k (spatialPartial k ψ) q) * S₀ i j q)) := by
  intro hw₂ hS02_sym hS02
  let B₀ : ScalarField N := fun q ↦ dψ_F q * dn_H q - functionalDerivPsi1 m ψ n P₀ q * dn_F q
  let B₁ : ScalarField N := fun q ↦ ∑ i : Fin N, w₁ i q *
    (m⁻¹ * (∑ j : Fin N, P₀ j q * spatialPartial j (spatialPartial i ψ) q) +
      m⁻¹ * (∑ j : Fin N, spatialPartial j ψ q * spatialPartial j (P₀ i) q) +
      m⁻¹ * (∑ j : Fin N, spatialPartial j (spatialPartial j ψ) q) * P₀ i q)
  let B₂ : ScalarField N := fun q ↦ (∑ i : Fin N, w₁ i q * (-m⁻¹ * tensorDiv2 S₀ q i)) +
    ∑ i : Fin N, ∑ j : Fin N, Q₁ i j q *
      (m⁻¹ * (∑ k : Fin N, spatialPartial k ψ q * spatialPartial k (fun x ↦ S₀ i j x) q) +
        m⁻¹ * (∑ k : Fin N, spatialPartial k (spatialPartial i ψ) q * S₀ k j q) +
        m⁻¹ * (∑ k : Fin N, S₀ i k q * spatialPartial k (spatialPartial j ψ) q) +
        m⁻¹ * (∑ k : Fin N, spatialPartial k (spatialPartial k ψ) q) * S₀ i j q)
  let F₁ : ScalarField N := fun q ↦ ∑ i : Fin N, P₀ i q * (∑ I : Fin N,
    (w₁ I q * spatialPartial I (functionalDerivP01 m ψ i) q -
      functionalDerivP01 m ψ I q * spatialPartial I (w₁ i) q))
  let F₂ : ScalarField N := fun q ↦ ∑ i : Fin N, ∑ j : Fin N, S₀ i j q * (∑ I : Fin N,
    (w₁ I q * spatialPartial I (functionalDerivS02 m i j) q -
      functionalDerivP01 m ψ I q * spatialPartial I (Q₁ i j) q))
  let F₃ : ScalarField N := fun q ↦ ∑ i : Fin N, ∑ j : Fin N, S₀ i j q *
    dyadSymm (fun a b x ↦ ∑ I : Fin N, (Q₁ a I x * spatialPartial I (functionalDerivP01 m ψ b) x -
      functionalDerivS02 m a I x * spatialPartial I (w₁ b) x)) i j q
  rw [closurePoissonBracketSmooth_m2 P₀ w₁ (functionalDerivP01 m ψ) hw₁ hw₂ S₀ Q₁
    (functionalDerivS02 m) hS hQ₁_sym hS02_sym hQ₁ hS02 dψ_F (functionalDerivPsi1 m ψ n P₀)
    dn_F dn_H hInt1 hInt2 hInt3]
  change (∫ q, B₀ q) - (∫ q, F₁ q) - (∫ q, F₂ q) - (∫ q, F₃ q) = _
  have hP0_ibp : -(∫ q, F₁ q) = ∫ q, B₁ q := by
    rw [← integral_neg, show (fun q ↦ -F₁ q) = fun q ↦ B₁ q - m⁻¹ *
          spatialDiv (fun I x ↦ (∑ i : Fin N, P₀ i x * w₁ i x) * spatialPartial I ψ x) q from
        funext fun q ↦ m1_hamiltonian_P0_variation_ibp m ψ P₀ w₁ q (hψ.contDiffAt.of_le (by simp))
          (fun i ↦ hP₀ i q) (fun i ↦ (hw₁ i).differentiable (by simp) q),
      integral_sub (f := B₁) hInt_p0 hInt_divP, integral_const_mul, hDivP0, mul_zero, sub_zero]
  have hS0_ibp : -(∫ q, F₂ q) - (∫ q, F₃ q) = ∫ q, B₂ q := by
    rw [sub_eq_add_neg, ← neg_add, ← integral_add hInt2 hInt3, ← integral_neg,
      show (fun q ↦ -(F₂ q + F₃ q)) = fun q ↦ B₂ q -
          m⁻¹ * spatialDiv (fun I x ↦
            (∑ i : Fin N, ∑ j : Fin N, S₀ i j x * Q₁ i j x) * spatialPartial I ψ x) q +
          m⁻¹ * spatialDiv (fun j x ↦ ∑ i : Fin N, S₀ j i x * w₁ i x) q from funext fun q ↦ by
        rw [neg_add, ← sub_eq_add_neg]; exact m2_hamiltonian_S0_variation_ibp m ψ w₁ S₀ Q₁ q hS
          hQ₁_sym (hψ.contDiffAt.of_le (by simp)) (fun i ↦ (hw₁ i).differentiable (by simp) q)
          (fun i j ↦ hS₀ i j q) (fun i j ↦ (hQ₁ i j).differentiable (by simp) q),
      integral_add (f := fun q ↦ B₂ q - _) (hInt_s0.sub hInt_divQ) hInt_divW,
      integral_sub (f := B₂) hInt_s0 hInt_divQ, integral_const_mul, integral_const_mul,
      hDivQ0, hDivW0]; ring
  trans ∫ q : ConfigSpace N, B₀ q + B₁ q + B₂ q
  · rw [integral_add (f := fun q ↦ B₀ q + B₁ q) (g := B₂) (hInt_can.add hInt_p0) hInt_s0,
      integral_add (f := B₀) (g := B₁) hInt_can hInt_p0]; linarith [hP0_ibp, hS0_ibp]
  · congr 1; funext q
    simp only [B₀, B₁, B₂]; rw [hdn_H q, functionalDerivN1_eq, functionalDerivPsi1_eq]
    simp only [mul_add, mul_sub, mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]; ring

end Papers.arxiv_2308_02733

end
