module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04857.UniversalModel

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic

/-!
# Proposition 2.1, Appendix A, and Seiberg-Witten Maps

This module formalizes Section 1's Seiberg-Witten field redefinitions (Eqs. (1.17)–(1.19)),
the Bianchi tensor $\mathcal{B}_b{}^{de}$ (Eq. (2.2)), Appendix A, and Proposition 2.1
(Eqs. (2.3) and (A.15)) of V. G. Kupriyanov, M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`).

## Main declarations

* `Papers.«arxiv-2304.04857».bianchiTensorB`: The tensor
  $\mathcal{B}_b{}^{de}(A) = (\rho^{-1})^d_j (\partial_A^j \rho^m_b - \partial_A^m \rho^j_b)
  (\rho^{-1})^e_m$ (Eq. (2.2)).
* `Papers.«arxiv-2304.04857».partialDeriv_matrix_of_mul_inv` and
  `Papers.«arxiv-2304.04857».bianchiTensorB_rewrite_rhoInv`: Appendix A Eqs. (A.2)–(A.3) derived
  directly from local invertibility $\rho^{-1}\rho = \mathbb{1}$ and differentiability.
* `Papers.«arxiv-2304.04857».universal_bianchiTensorB_eq_structureConstants`: Proposition 2.1(i)
  (Eq. (2.3)) proved unconditionally on `universalDomain sc`.
* `Papers.«arxiv-2304.04857».swTransformedGamma`,
  `Papers.«arxiv-2304.04857».swTransformedRho`, and
  `Papers.«arxiv-2304.04857».swTransformedRhoInv`: Seiberg-Witten transformed matrices
  (Eqs. (1.17)–(1.19) and Appendix A).
* `Papers.«arxiv-2304.04857».bianchiTensorB_sw_invariant` and
  `Papers.«arxiv-2304.04857».bianchiTensorB_eq_structureConstants_of_seibergWitten`:
  Proposition 2.1(ii) (Eq. (A.15)), proving invariance of $\mathcal{B}_b{}^{de}$ under
  $C^2$ invertible Seiberg-Witten maps.

## Source correspondence

* Section 1, Eqs. (1.17)–(1.19) (lines 257–265): `swTransformedGamma`,
  `swTransformedRho`, `swTransformedRhoInv`
* Section 2, Eq. (2.2) (line 295): `bianchiTensorB`
* Section 2, Proposition 2.1 & Eq. (2.3) (lines 303–312):
  `bianchiTensorB_eq_structureConstants_universalOn`,
  `universal_bianchiTensorB_eq_structureConstants`,
  `bianchiTensorB_eq_structureConstants_of_seibergWitten`
* Appendix A, Eqs. (A.1)–(A.15) (lines 782–883):
  `partialDeriv_matrix_of_mul_inv`, `bianchiTensorB_rewrite_rhoInv`, `appendixATermI`–`IV`,
  `universal_four_terms_sumOn`, `bianchiTensorB_sw_invariant`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section AppendixAAndProposition1

variable {d : ℕ}

/-- The tensor $\mathcal{B}_b{}^{de}(A) = (\rho^{-1}(A))^d_j (\partial_A^j \rho^m_b(A) -
\partial_A^m \rho^j_b(A)) (\rho^{-1}(A))^e_m$ appearing in the deformed Bianchi identity
(Eq. (2.2), line 295). -/
noncomputable def bianchiTensorB
    (ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) (b d' e : Fin d) : ℝ :=
  ∑ j : Fin d, ∑ m : Fin d,
    ρInv A d' j *
      (partialDeriv j (fun A' ↦ ρ A' m b) A -
        partialDeriv m (fun A' ↦ ρ A' j b) A) *
      ρInv A e m

lemma bianchiTensorB_def
    (ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) (b d' e : Fin d) :
    bianchiTensorB ρ ρInv A b d' e =
      ∑ j : Fin d, ∑ m : Fin d,
        ρInv A d' j *
          (partialDeriv j (fun A' ↦ ρ A' m b) A -
            partialDeriv m (fun A' ↦ ρ A' j b) A) *
          ρInv A e m := by
  rw [bianchiTensorB]

/-- Skew-symmetry of $\mathcal{B}_b{}^{de}(A)$ in its upper indices $(d, e)$:
$\mathcal{B}_b{}^{de}(A) = -\mathcal{B}_b{}^{ed}(A)$. -/
theorem bianchiTensorB_skew
    (ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) (b d' e : Fin d) :
    bianchiTensorB ρ ρInv A b d' e = -bianchiTensorB ρ ρInv A b e d' := by
  rw [bianchiTensorB_def, bianchiTensorB_def, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Appendix A, Eq. (A.2) (line 791): differentiating $\rho(A)\rho^{-1}(A) = \mathbb{1}$ in a
neighborhood of $A$ with respect to $A_j$ and multiplying by $\rho(A)$ on the right gives
$\partial_A^j \rho^m_b = -\rho^m_s \rho^q_b \partial_A^j (\rho^{-1})^s_q$. -/
theorem partialDeriv_matrix_of_mul_inv
    (ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (A : Fin d → ℝ)
    (h_inv_near : ∀ᶠ A' in nhds A, ρInv A' * ρ A' = 1)
    (hρ_diff : ∀ m s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' m s) A)
    (hρInv_diff : ∀ s q : Fin d, DifferentiableAt ℝ (fun A' ↦ ρInv A' s q) A)
    (j m b : Fin d) :
    partialDeriv j (fun A' ↦ ρ A' m b) A =
      -∑ s : Fin d, ∑ q : Fin d,
        ρ A m s * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' s q) A := by
  have h_inv_mul : ρInv A * ρ A = 1 := h_inv_near.self_of_nhds
  have h_mul_near : ∀ᶠ A' in nhds A, ρ A' * ρInv A' = 1 :=
    h_inv_near.mono fun _ h ↦ mul_eq_one_comm.mp h
  have h_mul_deriv :
      ∀ q : Fin d,
        ∑ s : Fin d,
          (partialDeriv j (fun A' ↦ ρ A' m s) A * ρInv A s q +
            ρ A m s * partialDeriv j (fun A' ↦ ρInv A' s q) A) = 0 := by
    intro q
    have hev :
        (fun A' : Fin d → ℝ ↦ ∑ s : Fin d, ρ A' m s * ρInv A' s q) =ᶠ[nhds A]
          fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) m q :=
      h_mul_near.mono fun A' hA' ↦ by
        simpa only [Matrix.mul_apply] using congr_fun (congr_fun hA' m) q
    have hcongr := Dynamics.partialDeriv_congr_eventuallyEq j hev
    rw [Dynamics.partialDeriv_const] at hcongr
    rw [Dynamics.partialDeriv_finset_sum Finset.univ j
      (fun s _ ↦ (hρ_diff m s).fun_mul (hρInv_diff s q))] at hcongr
    refine Eq.trans ?_ hcongr
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact (Dynamics.partialDeriv_mul j (hρ_diff m s) (hρInv_diff s q)).symm
  have h0 :
      ∑ q : Fin d,
        (∑ s : Fin d,
          (partialDeriv j (fun A' ↦ ρ A' m s) A * ρInv A s q +
            ρ A m s * partialDeriv j (fun A' ↦ ρInv A' s q) A)) * ρ A q b = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [h_mul_deriv q, zero_mul]
  have hsplit :
      (∑ q : Fin d,
        (∑ s : Fin d,
          (partialDeriv j (fun A' ↦ ρ A' m s) A * ρInv A s q +
            ρ A m s * partialDeriv j (fun A' ↦ ρInv A' s q) A)) * ρ A q b) =
      (∑ s : Fin d, partialDeriv j (fun A' ↦ ρ A' m s) A * (ρInv A * ρ A) s b) +
        (∑ s : Fin d, ∑ q : Fin d,
          ρ A m s * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' s q) A) := by
    simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [h_inv_mul] at hsplit
  have h1 :
      (∑ s : Fin d, partialDeriv j (fun A' ↦ ρ A' m s) A * (1 : Matrix (Fin d) (Fin d) ℝ) s b) =
        partialDeriv j (fun A' ↦ ρ A' m b) A := by
    simp [Matrix.one_apply]
  linarith

/-- Appendix A, Eq. (A.3) (lines 794–799): rewriting $\mathcal{B}_b{}^{de}(A)$ in terms of
derivatives of $\rho^{-1}(A)$ gives
$\mathcal{B}_b{}^{de}(A) = -(\rho^{-1})^d_j \rho^q_b \partial_A^j (\rho^{-1})^e_q +
(\rho^{-1})^e_j \rho^q_b \partial_A^j (\rho^{-1})^d_q$. -/
theorem bianchiTensorB_rewrite_rhoInv
    (ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (A : Fin d → ℝ)
    (h_inv_near : ∀ᶠ A' in nhds A, ρInv A' * ρ A' = 1)
    (hρ_diff : ∀ m s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' m s) A)
    (hρInv_diff : ∀ s q : Fin d, DifferentiableAt ℝ (fun A' ↦ ρInv A' s q) A)
    (b d' e : Fin d) :
    bianchiTensorB ρ ρInv A b d' e =
      -(∑ j : Fin d, ∑ q : Fin d,
          ρInv A d' j * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' e q) A) +
       (∑ j : Fin d, ∑ q : Fin d,
          ρInv A e j * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' d' q) A) := by
  have h_inv_mul : ρInv A * ρ A = 1 := h_inv_near.self_of_nhds
  have h_deriv_rho :
      ∀ j m b' : Fin d,
        partialDeriv j (fun A' ↦ ρ A' m b') A =
          -∑ s : Fin d, ∑ q : Fin d,
            ρ A m s * ρ A q b' * partialDeriv j (fun A' ↦ ρInv A' s q) A :=
    fun j m b' ↦ partialDeriv_matrix_of_mul_inv ρ ρInv A h_inv_near hρ_diff hρInv_diff j m b'
  have h_inv_entry :
      ∀ c₂ s : Fin d,
        (∑ m : Fin d, ρInv A c₂ m * ρ A m s) = if c₂ = s then 1 else 0 := by
    intro c₂ s
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun h_inv_mul c₂) s
  have h1 :
      ∀ c₁ c₂ : Fin d,
        (∑ j : Fin d, ∑ m : Fin d,
          ρInv A c₁ j *
            (-∑ s : Fin d, ∑ q : Fin d,
              ρ A m s * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' s q) A) *
            ρInv A c₂ m) =
        -(∑ j : Fin d, ∑ q : Fin d,
            ρInv A c₁ j * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' c₂ q) A) := by
    intro c₁ c₂
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm :
        (∑ m : Fin d,
          ρInv A c₁ j *
            (-∑ s : Fin d, ∑ q : Fin d,
              ρ A m s * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' s q) A) *
            ρInv A c₂ m) =
        -∑ s : Fin d, (∑ m : Fin d, ρInv A c₂ m * ρ A m s) *
          (∑ q : Fin d, ρInv A c₁ j * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' s q) A) := by
      have hpull :
          ∀ m : Fin d,
            ρInv A c₁ j *
              (-∑ s : Fin d, ∑ q : Fin d,
                ρ A m s * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' s q) A) *
              ρInv A c₂ m =
            -∑ s : Fin d, ∑ q : Fin d,
              (ρInv A c₂ m * ρ A m s) *
                (ρInv A c₁ j * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' s q) A) := by
        intro m
        rw [mul_neg, neg_mul]
        congr 1
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      simp_rw [hpull, Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
    have h_collapse :
        (∑ s : Fin d, (∑ m : Fin d, ρInv A c₂ m * ρ A m s) *
          (∑ q : Fin d, ρInv A c₁ j * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' s q) A)) =
        ∑ s : Fin d, (if c₂ = s then (1 : ℝ) else 0) *
          (∑ q : Fin d, ρInv A c₁ j * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' s q) A) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [h_inv_entry c₂ s]
    rw [hm, h_collapse]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [bianchiTensorB_def]
  simp_rw [h_deriv_rho]
  have hsplit :
      (∑ j : Fin d, ∑ m : Fin d,
        ρInv A d' j *
          ((-∑ s : Fin d, ∑ q : Fin d,
              ρ A m s * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' s q) A) -
            (-∑ s : Fin d, ∑ q : Fin d,
              ρ A j s * ρ A q b * partialDeriv m (fun A' ↦ ρInv A' s q) A)) *
          ρInv A e m) =
      (∑ j : Fin d, ∑ m : Fin d,
        ρInv A d' j *
          (-∑ s : Fin d, ∑ q : Fin d,
            ρ A m s * ρ A q b * partialDeriv j (fun A' ↦ ρInv A' s q) A) *
          ρInv A e m) -
      (∑ m : Fin d, ∑ j : Fin d,
        ρInv A e m *
          (-∑ s : Fin d, ∑ q : Fin d,
            ρ A j s * ρ A q b * partialDeriv m (fun A' ↦ ρInv A' s q) A) *
          ρInv A d' j) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun m j ↦ ρInv A e m *
        (-∑ s : Fin d, ∑ q : Fin d,
          ρ A j s * ρ A q b * partialDeriv m (fun A' ↦ ρInv A' s q) A) *
        ρInv A d' j)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsplit, h1 d' e, h1 e d', sub_neg_eq_add]

/-- Term (I) in Appendix A, Eq. (A.7) (line 818):
$(\mathrm{I}) = \gamma^e_j \partial_A^j \gamma^d_q - \gamma^d_j \partial_A^j \gamma^e_q$. -/
noncomputable def appendixATermI
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) (d' e q : Fin d) : ℝ :=
  ∑ j : Fin d,
    (γ A e j * partialDeriv j (fun A' ↦ γ A' d' q) A -
      γ A d' j * partialDeriv j (fun A' ↦ γ A' e q) A)

lemma appendixATermI_def
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) (d' e q : Fin d) :
    appendixATermI γ A d' e q =
      ∑ j : Fin d,
        (γ A e j * partialDeriv j (fun A' ↦ γ A' d' q) A -
          γ A d' j * partialDeriv j (fun A' ↦ γ A' e q) A) := by
  rw [appendixATermI]

/-- Term (II) in Appendix A, Eq. (A.7) (line 819):
$(\mathrm{II}) = \gamma^d_j f^{je}_q - \gamma^e_j f^{jd}_q$. -/
def appendixATermII (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) (d' e q : Fin d) : ℝ :=
  ∑ j : Fin d, (γ A d' j * sc.f j e q - γ A e j * sc.f j d' q)

lemma appendixATermII_def (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) (d' e q : Fin d) :
    appendixATermII sc γ A d' e q =
      ∑ j : Fin d, (γ A d' j * sc.f j e q - γ A e j * sc.f j d' q) := by
  rw [appendixATermII]

/-- Term (III) in Appendix A, Eq. (A.7) (line 820):
$(\mathrm{III}) = f^{ad}_j A_a \partial_A^j \gamma^e_q - f^{ae}_j A_a \partial_A^j \gamma^d_q$. -/
noncomputable def appendixATermIII (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) (d' e q : Fin d) : ℝ :=
  ∑ j : Fin d,
    (adjMatrix sc A d' j * partialDeriv j (fun A' ↦ γ A' e q) A -
      adjMatrix sc A e j * partialDeriv j (fun A' ↦ γ A' d' q) A)

lemma appendixATermIII_def (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : Fin d → ℝ) (d' e q : Fin d) :
    appendixATermIII sc γ A d' e q =
      ∑ j : Fin d,
        (adjMatrix sc A d' j * partialDeriv j (fun A' ↦ γ A' e q) A -
          adjMatrix sc A e j * partialDeriv j (fun A' ↦ γ A' d' q) A) := by
  rw [appendixATermIII]

/-- Term (IV) in Appendix A, Eq. (A.7) (line 821):
$(\mathrm{IV}) = f^{ae}_j A_a f^{jd}_q - f^{ad}_j A_a f^{je}_q$. -/
def appendixATermIV (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (d' e q : Fin d) : ℝ :=
  ∑ j : Fin d, (adjMatrix sc A e j * sc.f j d' q - adjMatrix sc A d' j * sc.f j e q)

lemma appendixATermIV_def (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (d' e q : Fin d) :
    appendixATermIV sc A d' e q =
      ∑ j : Fin d, (adjMatrix sc A e j * sc.f j d' q - adjMatrix sc A d' j * sc.f j e q) := by
  rw [appendixATermIV]

/-- Appendix A, Eq. (A.9) (line 831) on domain $U$:
$(\mathrm{I}) = -f^{de}_j \gamma^j_q$ by the first master equation (1.12). -/
theorem appendixATermI_eqOn (sc : LieStructureConstants d) {U : Set (Fin d → ℝ)}
    {γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (h1 : FirstMasterEquationOn sc U γ) {A : Fin d → ℝ} (hA : A ∈ U) (d' e q : Fin d) :
    appendixATermI γ A d' e q = -∑ j : Fin d, sc.f d' e j * γ A j q := by
  rw [appendixATermI_def]
  rw [firstMasterEquationOn_iff] at h1
  rw [h1 A hA e d' q, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sc.skew e d' j]
  ring

/-- Appendix A, Eq. (A.10) (lines 834–838):
$(\mathrm{IV}) = -f^{de}_j (\mathrm{i}\hat{A}^j_q)$ by the Jacobi identity (1.11). -/
theorem appendixATermIV_eq (sc : LieStructureConstants d)
    (A : Fin d → ℝ) (d' e q : Fin d) :
    appendixATermIV sc A d' e q = -∑ j : Fin d, sc.f d' e j * adjMatrix sc A j q := by
  have h := (isAdjointEquivariantMatrix_iff sc _).mp
    (isAdjointEquivariantMatrix_adjMatrix sc) A d' e q
  have hpd :
      ∀ j : Fin d, partialDeriv j (fun A' ↦ adjMatrix sc A' e q) A = sc.f j e q :=
    fun j ↦ partialDeriv_adjMatrix sc A j e q
  simp_rw [hpd] at h
  rw [appendixATermIV_def]
  have hrew :
      (∑ j : Fin d, (adjMatrix sc A e j * sc.f j d' q - adjMatrix sc A d' j * sc.f j e q)) =
      (∑ j : Fin d, (adjMatrix sc A e j * sc.f j d' q + adjMatrix sc A j q * sc.f d' e j)) -
        (∑ j : Fin d, adjMatrix sc A d' j * sc.f j e q) -
        (∑ j : Fin d, sc.f d' e j * adjMatrix sc A j q) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Appendix A, Eq. (A.12) (lines 842–849) on domain $U$:
$(\mathrm{III}) = -(\mathrm{II}) + 2 f^{de}_j \gamma^j_q$ by adjoint equivariance of $\gamma(A)$. -/
theorem appendixATermIII_eqOn (sc : LieStructureConstants d) {U : Set (Fin d → ℝ)}
    {γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (h_adj : IsAdjointEquivariantMatrixOn sc U γ) {A : Fin d → ℝ} (hA : A ∈ U)
    (d' e q : Fin d) :
    appendixATermIII sc γ A d' e q =
      -appendixATermII sc γ A d' e q + 2 * ∑ j : Fin d, sc.f d' e j * γ A j q := by
  rw [appendixATermIII_def, appendixATermII_def]
  rw [isAdjointEquivariantMatrixOn_iff] at h_adj
  have h1 := h_adj A hA d' e q
  have h2 := h_adj A hA e d' q
  have hsub :
      (∑ j : Fin d,
        (adjMatrix sc A d' j * partialDeriv j (fun A' ↦ γ A' e q) A -
          adjMatrix sc A e j * partialDeriv j (fun A' ↦ γ A' d' q) A)) =
      (∑ j : Fin d, adjMatrix sc A d' j * partialDeriv j (fun A' ↦ γ A' e q) A) -
        (∑ j : Fin d, adjMatrix sc A e j * partialDeriv j (fun A' ↦ γ A' d' q) A) :=
    Finset.sum_sub_distrib _ _
  rw [hsub, h1, h2]
  simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sc.skew e d' j]
  ring

/-- Appendix A, Eq. (A.8) (lines 825 and 852) on domain $U$:
$(\mathrm{I}) + (\mathrm{II}) + (\mathrm{III}) + (\mathrm{IV}) = f^{de}_j (\rho^{-1})^j_q$ for
$\rho^{-1} = \gamma - \mathrm{i}\hat{A}$. -/
theorem universal_four_terms_sumOn (sc : LieStructureConstants d) {U : Set (Fin d → ℝ)}
    {γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (h1 : FirstMasterEquationOn sc U γ) (h_adj : IsAdjointEquivariantMatrixOn sc U γ)
    {A : Fin d → ℝ} (hA : A ∈ U) (d' e q : Fin d) :
    appendixATermI γ A d' e q + appendixATermII sc γ A d' e q +
      appendixATermIII sc γ A d' e q + appendixATermIV sc A d' e q =
      ∑ j : Fin d, sc.f d' e j * universalRhoInv sc γ A j q := by
  rw [appendixATermI_eqOn sc h1 hA, appendixATermIII_eqOn sc h_adj hA, appendixATermIV_eq sc]
  have h_rhs :
      (∑ j : Fin d, sc.f d' e j * universalRhoInv sc γ A j q) =
      (∑ j : Fin d, sc.f d' e j * γ A j q) -
        (∑ j : Fin d, sc.f d' e j * adjMatrix sc A j q) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [universalRhoInv_def, Matrix.sub_apply]
    ring
  linarith

/-- Proposition 2.1(i) (Eq. (2.3), line 308, proved in Appendix A) on any open domain $U$: if
$\rho^{-1} = \gamma - \mathrm{i}\hat{A}$ satisfies $\rho^{-1}\rho = \mathbb{1}$ on $U$ with
$\gamma$ solving the first master equation and adjoint equivariance on $U$, then
$\mathcal{B}_b{}^{de}(A) = f^{de}_b$ for all $A \in U$. -/
theorem bianchiTensorB_eq_structureConstants_universalOn (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) {A : Fin d → ℝ} (hA : A ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h_adj : IsAdjointEquivariantMatrixOn sc U γ)
    (hγ_diff : ∀ e q : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' e q) A)
    (hρ_diff : ∀ e q : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' e q) A)
    (h_inv : ∀ B ∈ U, universalRhoInv sc γ B * ρ B = 1)
    (b d' e : Fin d) :
    bianchiTensorB ρ (universalRhoInv sc γ) A b d' e = sc.f d' e b := by
  have h_inv_near : ∀ᶠ A' in nhds A, universalRhoInv sc γ A' * ρ A' = 1 :=
    Filter.eventually_of_mem (hU.mem_nhds hA) fun B hB ↦ h_inv B hB
  have h_inv_mul : universalRhoInv sc γ A * ρ A = 1 := h_inv A hA
  have hρInv_diff :
      ∀ s q : Fin d, DifferentiableAt ℝ (fun A' ↦ universalRhoInv sc γ A' s q) A := by
    intro s q
    have hfun :
        (fun A' ↦ universalRhoInv sc γ A' s q) =
          fun A' ↦ γ A' s q - adjMatrix sc A' s q :=
      funext fun A' ↦ by rw [universalRhoInv_def, Matrix.sub_apply]
    rw [hfun]
    exact (hγ_diff s q).fun_sub (differentiableAt_adjMatrix sc A s q)
  rw [bianchiTensorB_rewrite_rhoInv ρ (universalRhoInv sc γ) A h_inv_near hρ_diff hρInv_diff b d'
    e]
  have hderiv_rhoInv :
      ∀ j s q : Fin d,
        partialDeriv j (fun A' ↦ universalRhoInv sc γ A' s q) A =
          partialDeriv j (fun A' ↦ γ A' s q) A - sc.f j s q := by
    intro j s q
    have hfun :
        (fun A' ↦ universalRhoInv sc γ A' s q) =
          fun A' ↦ γ A' s q - adjMatrix sc A' s q :=
      funext fun A' ↦ by rw [universalRhoInv_def, Matrix.sub_apply]
    rw [hfun, Dynamics.partialDeriv_sub j (hγ_diff s q) (differentiableAt_adjMatrix sc A s q),
      partialDeriv_adjMatrix]
  simp_rw [hderiv_rhoInv]
  have hexpand :
      -(∑ j : Fin d, ∑ q : Fin d,
          universalRhoInv sc γ A d' j * ρ A q b *
            (partialDeriv j (fun A' ↦ γ A' e q) A - sc.f j e q)) +
       (∑ j : Fin d, ∑ q : Fin d,
          universalRhoInv sc γ A e j * ρ A q b *
            (partialDeriv j (fun A' ↦ γ A' d' q) A - sc.f j d' q)) =
      ∑ q : Fin d,
        (appendixATermI γ A d' e q + appendixATermII sc γ A d' e q +
          appendixATermIII sc γ A d' e q + appendixATermIV sc A d' e q) * ρ A q b := by
    have hdef :
        ∀ r s : Fin d, universalRhoInv sc γ A r s = γ A r s - adjMatrix sc A r s :=
      fun r s ↦ by rw [universalRhoInv_def, Matrix.sub_apply]
    simp_rw [hdef]
    simp_rw [appendixATermI_def, appendixATermII_def, appendixATermIII_def, appendixATermIV_def]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j q ↦ (γ A d' j - adjMatrix sc A d' j) * ρ A q b *
        (partialDeriv j (fun A' ↦ γ A' e q) A - sc.f j e q))]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j q ↦ (γ A e j - adjMatrix sc A e j) * ρ A q b *
        (partialDeriv j (fun A' ↦ γ A' d' q) A - sc.f j d' q))]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand]
  simp_rw [universal_four_terms_sumOn sc h1 h_adj hA d' e]
  have hmul :
      (∑ q : Fin d, (∑ j : Fin d, sc.f d' e j * universalRhoInv sc γ A j q) * ρ A q b) =
        ∑ j : Fin d, sc.f d' e j * (universalRhoInv sc γ A * ρ A) j b := by
    simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hmul, h_inv_mul]
  simp [Matrix.one_apply]

/-- Proposition 2.1(i) (Eq. (2.3), line 308) for the concrete
universal Poisson gauge model (`universalGamma sc`, `universalRho sc`, `universalRhoInv sc`) on
`universalDomain sc` ($\|\mathrm{i}\hat{A}\|_\infty < 2\pi$). -/
theorem universal_bianchiTensorB_eq_structureConstants (sc : LieStructureConstants d)
    {A : Fin d → ℝ} (hA : A ∈ universalDomain sc) (b d' e : Fin d) :
    bianchiTensorB (universalRho sc) (universalRhoInv sc (universalGamma sc)) A b d' e =
      sc.f d' e b :=
  bianchiTensorB_eq_structureConstants_universalOn sc (isOpen_universalDomain_set sc)
    (universalGamma sc) (universalRho sc) hA
    (firstMasterEquationOn_universal sc)
    (isAdjointEquivariantMatrixOn_universalGamma sc)
    (fun e' q' ↦ differentiableAt_universalGamma sc hA e' q')
    (fun e' q' ↦ differentiableAt_universalRho sc A e' q')
    (fun _ hB ↦ universalRhoInv_mul_universalRho sc hB) b d' e

end AppendixAAndProposition1

section SeibergWittenMaps

variable {d : ℕ}

/-- The Seiberg-Witten transformed matrix $\tilde{\gamma}^i_j(\tilde{A}) =
\left(\gamma^i_k(A) \frac{\partial \tilde{A}_j}{\partial A_k}\right)\big|_{A = A(\tilde{A})}$
under an invertible field redefinition $A \leftrightarrow \tilde{A}$
(Eq. (1.19), line 265). -/
noncomputable def swTransformedGamma
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (toTilde invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∑ k : Fin d,
      γ (invTilde A_tilde) i k *
        partialDeriv k (fun A ↦ toTilde A j) (invTilde A_tilde)

lemma swTransformedGamma_def
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (toTilde invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ) :
    swTransformedGamma γ toTilde invTilde A_tilde =
      Matrix.of fun i j ↦
        ∑ k : Fin d,
          γ (invTilde A_tilde) i k *
            partialDeriv k (fun A ↦ toTilde A j) (invTilde A_tilde) := by
  rw [swTransformedGamma]

@[simp]
lemma swTransformedGamma_apply
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (toTilde invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ) (i j : Fin d) :
    swTransformedGamma γ toTilde invTilde A_tilde i j =
      ∑ k : Fin d,
        γ (invTilde A_tilde) i k *
          partialDeriv k (fun A ↦ toTilde A j) (invTilde A_tilde) := by
  rw [swTransformedGamma_def, Matrix.of_apply]

/-- The Seiberg-Witten transformed matrix $\tilde{\rho}^i_a(\tilde{A}) =
\left(\frac{\partial A_s}{\partial \tilde{A}_i} \rho^s_a(A)\right)\big|_{A = A(\tilde{A})}$
under an invertible field redefinition $A \leftrightarrow \tilde{A}$
(Eq. (1.19), line 265). -/
noncomputable def swTransformedRho
    (ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i a ↦
    ∑ s : Fin d,
      partialDeriv i (fun A' ↦ invTilde A' s) A_tilde *
        ρ (invTilde A_tilde) s a

lemma swTransformedRho_def
    (ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ) :
    swTransformedRho ρ invTilde A_tilde =
      Matrix.of fun i a ↦
        ∑ s : Fin d,
          partialDeriv i (fun A' ↦ invTilde A' s) A_tilde *
            ρ (invTilde A_tilde) s a := by
  rw [swTransformedRho]

@[simp]
lemma swTransformedRho_apply
    (ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ) (i a : Fin d) :
    swTransformedRho ρ invTilde A_tilde i a =
      ∑ s : Fin d,
        partialDeriv i (fun A' ↦ invTilde A' s) A_tilde *
          ρ (invTilde A_tilde) s a := by
  rw [swTransformedRho_def, Matrix.of_apply]

/-- The inverse matrix $(\tilde{\rho}^{-1}(\tilde{A}))^d_j =
\left((\rho^{-1}(A))^d_p \frac{\partial \tilde{A}_j}{\partial A_p}\right)\big|_{A = A(\tilde{A})}$
of the Seiberg-Witten transformed matrix $\tilde{\rho}(\tilde{A})$
(Appendix A, line 867). -/
noncomputable def swTransformedRhoInv
    (ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (toTilde invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun d' j ↦
    ∑ p : Fin d,
      ρInv (invTilde A_tilde) d' p *
        partialDeriv p (fun A ↦ toTilde A j) (invTilde A_tilde)

lemma swTransformedRhoInv_def
    (ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (toTilde invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ) :
    swTransformedRhoInv ρInv toTilde invTilde A_tilde =
      Matrix.of fun d' j ↦
        ∑ p : Fin d,
          ρInv (invTilde A_tilde) d' p *
            partialDeriv p (fun A ↦ toTilde A j) (invTilde A_tilde) := by
  rw [swTransformedRhoInv]

@[simp]
lemma swTransformedRhoInv_apply
    (ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (toTilde invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ) (d' j : Fin d) :
    swTransformedRhoInv ρInv toTilde invTilde A_tilde d' j =
      ∑ p : Fin d,
        ρInv (invTilde A_tilde) d' p *
          partialDeriv p (fun A ↦ toTilde A j) (invTilde A_tilde) := by
  rw [swTransformedRhoInv_def, Matrix.of_apply]

/-- Appendix A, Eq. (A.15) (lines 865–878): under any $C^2$ locally invertible
Seiberg-Witten field redefinition $A \leftrightarrow \tilde{A}$, the tensor $\mathcal{B}_b{}^{de}$
is invariant:
$\tilde{\mathcal{B}}_b{}^{de}(\tilde{A}) = \mathcal{B}_b{}^{de}(A(\tilde{A}))$. -/
theorem bianchiTensorB_sw_invariant
    (ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (toTilde invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ)
    (hρ_diff : ∀ s b : Fin d, DifferentiableAt ℝ (fun A ↦ ρ A s b) (invTilde A_tilde))
    (hinv_c2 : ∀ s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ invTilde A' s) A_tilde)
    (hto_diff : ∀ m : Fin d, DifferentiableAt ℝ (fun A ↦ toTilde A m) (invTilde A_tilde))
    (h_rt : toTilde (invTilde A_tilde) = A_tilde)
    (h_comp : ∀ᶠ B in nhds (invTilde A_tilde), invTilde (toTilde B) = B)
    (b d' e : Fin d) :
    bianchiTensorB (swTransformedRho ρ invTilde)
      (swTransformedRhoInv ρInv toTilde invTilde) A_tilde b d' e =
    bianchiTensorB ρ ρInv (invTilde A_tilde) b d' e := by
  have hinv_diff : ∀ s : Fin d, DifferentiableAt ℝ (fun A' ↦ invTilde A' s) A_tilde :=
    fun s ↦ (hinv_c2 s).differentiableAt (by norm_num)
  have hinv_diff2 : ∀ i s : Fin d,
      DifferentiableAt ℝ (partialDeriv i (fun A' ↦ invTilde A' s)) A_tilde :=
    fun i s ↦ Dynamics.differentiableAt_partialDeriv (hinv_c2 s) i
  have hinv_symm : ∀ j m s : Fin d,
      partialDeriv j (partialDeriv m (fun A' ↦ invTilde A' s)) A_tilde =
        partialDeriv m (partialDeriv j (fun A' ↦ invTilde A' s)) A_tilde :=
    fun j m s ↦ Dynamics.partialDeriv_comm (hinv_c2 s) j m
  have hjac_inv : ∀ r s : Fin d,
      ∑ m : Fin d,
        partialDeriv r (fun A ↦ toTilde A m) (invTilde A_tilde) *
          partialDeriv m (fun A' ↦ invTilde A' s) A_tilde =
      if r = s then 1 else 0 := by
    intro r s
    have hcomp_s :
        (fun B ↦ invTilde (toTilde B) s) =ᶠ[nhds (invTilde A_tilde)] fun B ↦ B s :=
      h_comp.mono fun B hB ↦ congr_fun hB s
    have h1 := Dynamics.partialDeriv_congr_eventuallyEq r hcomp_s
    rw [partialDeriv_coord] at h1
    have hchain := Dynamics.partialDeriv_comp_vec
      (g := fun A' ↦ invTilde A' s) (φ := toTilde) (x := invTilde A_tilde)
      (by simpa only [h_rt] using hinv_diff s) (differentiableAt_pi.mpr hto_diff) r
    have h2 :
        ∑ m : Fin d,
          partialDeriv r (fun A ↦ toTilde A m) (invTilde A_tilde) *
            partialDeriv m (fun A' ↦ invTilde A' s) A_tilde =
          partialDeriv r ((fun A' ↦ invTilde A' s) ∘ toTilde) (invTilde A_tilde) := by
      rw [hchain, h_rt]
      refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    rw [h2]
    change partialDeriv r (fun B ↦ invTilde (toTilde B) s) (invTilde A_tilde) =
      if r = s then 1 else 0
    rw [h1]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hsr : s ≠ r := Ne.symm hrs
      simp [hrs, hsr]
  rw [bianchiTensorB_def, bianchiTensorB_def]
  have hderiv_swRho :
      ∀ j m : Fin d,
        partialDeriv j (fun A' ↦ swTransformedRho ρ invTilde A' m b) A_tilde =
          ∑ s : Fin d,
            (partialDeriv j (partialDeriv m (fun A' ↦ invTilde A' s)) A_tilde *
              ρ (invTilde A_tilde) s b +
            partialDeriv m (fun A' ↦ invTilde A' s) A_tilde *
              (∑ q : Fin d,
                partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
                  partialDeriv j (fun A' ↦ invTilde A' q) A_tilde)) := by
    intro j m
    simp only [swTransformedRho_apply]
    have hterm_diff :
        ∀ s ∈ (Finset.univ : Finset (Fin d)),
          DifferentiableAt ℝ
            (fun A' ↦ partialDeriv m (fun A'' ↦ invTilde A'' s) A' * ρ (invTilde A') s b)
            A_tilde := fun s _ ↦
      (hinv_diff2 m s).fun_mul
        ((hρ_diff s b).comp A_tilde (differentiableAt_pi.mpr hinv_diff))
    rw [Dynamics.partialDeriv_finset_sum Finset.univ j hterm_diff]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hcomp_diff : DifferentiableAt ℝ (fun A' ↦ ρ (invTilde A') s b) A_tilde :=
      (hρ_diff s b).comp A_tilde (differentiableAt_pi.mpr hinv_diff)
    rw [Dynamics.partialDeriv_mul j (hinv_diff2 m s) hcomp_diff]
    have hcomp_eq :
        partialDeriv j (fun A' ↦ ρ (invTilde A') s b) A_tilde =
          ∑ q : Fin d,
            partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
              partialDeriv j (fun A' ↦ invTilde A' q) A_tilde :=
      Dynamics.partialDeriv_comp_vec (hρ_diff s b) (differentiableAt_pi.mpr hinv_diff) j
    rw [hcomp_eq]
  simp_rw [hderiv_swRho, swTransformedRhoInv_apply]
  have hcancel_symm :
      ∀ j m : Fin d,
        (∑ s : Fin d,
          (partialDeriv j (partialDeriv m (fun A' ↦ invTilde A' s)) A_tilde *
            ρ (invTilde A_tilde) s b +
          partialDeriv m (fun A' ↦ invTilde A' s) A_tilde *
            (∑ q : Fin d,
              partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
                partialDeriv j (fun A' ↦ invTilde A' q) A_tilde))) -
        (∑ s : Fin d,
          (partialDeriv m (partialDeriv j (fun A' ↦ invTilde A' s)) A_tilde *
            ρ (invTilde A_tilde) s b +
          partialDeriv j (fun A' ↦ invTilde A' s) A_tilde *
            (∑ q : Fin d,
              partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
                partialDeriv m (fun A' ↦ invTilde A' q) A_tilde))) =
        ∑ s : Fin d, ∑ q : Fin d,
          partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
            (partialDeriv m (fun A' ↦ invTilde A' s) A_tilde *
              partialDeriv j (fun A' ↦ invTilde A' q) A_tilde -
            partialDeriv j (fun A' ↦ invTilde A' s) A_tilde *
              partialDeriv m (fun A' ↦ invTilde A' q) A_tilde) := by
    intro j m
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hinv_symm j m s]
    have hsub :
        (partialDeriv m (partialDeriv j (fun A' ↦ invTilde A' s)) A_tilde *
          ρ (invTilde A_tilde) s b +
        partialDeriv m (fun A' ↦ invTilde A' s) A_tilde *
          (∑ q : Fin d,
            partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
              partialDeriv j (fun A' ↦ invTilde A' q) A_tilde)) -
        (partialDeriv m (partialDeriv j (fun A' ↦ invTilde A' s)) A_tilde *
          ρ (invTilde A_tilde) s b +
        partialDeriv j (fun A' ↦ invTilde A' s) A_tilde *
          (∑ q : Fin d,
            partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
              partialDeriv m (fun A' ↦ invTilde A' q) A_tilde)) =
        partialDeriv m (fun A' ↦ invTilde A' s) A_tilde *
          (∑ q : Fin d,
            partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
              partialDeriv j (fun A' ↦ invTilde A' q) A_tilde) -
        partialDeriv j (fun A' ↦ invTilde A' s) A_tilde *
          (∑ q : Fin d,
            partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
              partialDeriv m (fun A' ↦ invTilde A' q) A_tilde) := by
      ring
    rw [hsub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hcancel_symm]
  have hFactor :
      ∀ j m : Fin d,
        (∑ p : Fin d,
          ρInv (invTilde A_tilde) d' p *
            partialDeriv p (fun A ↦ toTilde A j) (invTilde A_tilde)) *
        (∑ s : Fin d, ∑ q : Fin d,
          partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
            (partialDeriv m (fun A' ↦ invTilde A' s) A_tilde *
              partialDeriv j (fun A' ↦ invTilde A' q) A_tilde -
            partialDeriv j (fun A' ↦ invTilde A' s) A_tilde *
              partialDeriv m (fun A' ↦ invTilde A' q) A_tilde)) *
        (∑ r : Fin d,
          ρInv (invTilde A_tilde) e r *
            partialDeriv r (fun A ↦ toTilde A m) (invTilde A_tilde)) =
        ∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ q : Fin d,
          ρInv (invTilde A_tilde) d' p * ρInv (invTilde A_tilde) e r *
            partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
            (partialDeriv p (fun A ↦ toTilde A j) (invTilde A_tilde) *
              partialDeriv r (fun A ↦ toTilde A m) (invTilde A_tilde) *
              (partialDeriv m (fun A' ↦ invTilde A' s) A_tilde *
                partialDeriv j (fun A' ↦ invTilde A' q) A_tilde -
              partialDeriv j (fun A' ↦ invTilde A' s) A_tilde *
                partialDeriv m (fun A' ↦ invTilde A' q) A_tilde)) := by
    intro j m
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hFactor]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  conv_lhs =>
    arg 2; ext m
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hPull :
      (∑ p : Fin d, ∑ m : Fin d, ∑ j : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ q : Fin d,
        ρInv (invTilde A_tilde) d' p * ρInv (invTilde A_tilde) e r *
          partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
          (partialDeriv p (fun A ↦ toTilde A j) (invTilde A_tilde) *
            partialDeriv r (fun A ↦ toTilde A m) (invTilde A_tilde) *
            (partialDeriv m (fun A' ↦ invTilde A' s) A_tilde *
              partialDeriv j (fun A' ↦ invTilde A' q) A_tilde -
            partialDeriv j (fun A' ↦ invTilde A' s) A_tilde *
              partialDeriv m (fun A' ↦ invTilde A' q) A_tilde))) =
      ∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ q : Fin d,
        ρInv (invTilde A_tilde) d' p * ρInv (invTilde A_tilde) e r *
          partialDeriv q (fun A ↦ ρ A s b) (invTilde A_tilde) *
          ((∑ m : Fin d,
              partialDeriv r (fun A ↦ toTilde A m) (invTilde A_tilde) *
                partialDeriv m (fun A' ↦ invTilde A' s) A_tilde) *
            (∑ j : Fin d,
              partialDeriv p (fun A ↦ toTilde A j) (invTilde A_tilde) *
                partialDeriv j (fun A' ↦ invTilde A' q) A_tilde) -
          (∑ m : Fin d,
              partialDeriv r (fun A ↦ toTilde A m) (invTilde A_tilde) *
                partialDeriv m (fun A' ↦ invTilde A' q) A_tilde) *
            (∑ j : Fin d,
              partialDeriv p (fun A ↦ toTilde A j) (invTilde A_tilde) *
                partialDeriv j (fun A' ↦ invTilde A' s) A_tilde)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    conv_lhs =>
      arg 2; ext m
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    conv_lhs =>
      arg 2; ext m
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    conv_lhs =>
      arg 2; ext m
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_sub, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hPull]
  simp_rw [hjac_inv]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Finset.sum_sub_distrib, mul_sub]
  simp
  ring

/-- Proposition 2.1(ii) (line 310 and lines 879–883): if
$\mathcal{B}_c{}^{ab}(A) = f^{ab}_c$ holds at $A = A(\tilde{A})$, then
$\tilde{\mathcal{B}}_c{}^{ab}(\tilde{A}) = f^{ab}_c$ holds for the Seiberg-Witten transformed
model. -/
theorem bianchiTensorB_eq_structureConstants_of_seibergWitten
    (sc : LieStructureConstants d)
    (ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (toTilde invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ)
    (h_univ : ∀ b d' e : Fin d, bianchiTensorB ρ ρInv (invTilde A_tilde) b d' e = sc.f d' e b)
    (hρ_diff : ∀ s b : Fin d, DifferentiableAt ℝ (fun A ↦ ρ A s b) (invTilde A_tilde))
    (hinv_c2 : ∀ s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ invTilde A' s) A_tilde)
    (hto_diff : ∀ m : Fin d, DifferentiableAt ℝ (fun A ↦ toTilde A m) (invTilde A_tilde))
    (h_rt : toTilde (invTilde A_tilde) = A_tilde)
    (h_comp : ∀ᶠ B in nhds (invTilde A_tilde), invTilde (toTilde B) = B)
    (b d' e : Fin d) :
    bianchiTensorB (swTransformedRho ρ invTilde)
      (swTransformedRhoInv ρInv toTilde invTilde) A_tilde b d' e =
    sc.f d' e b := by
  rw [bianchiTensorB_sw_invariant ρ ρInv toTilde invTilde A_tilde
    hρ_diff hinv_c2 hto_diff h_rt h_comp b d' e]
  exact h_univ b d' e

/-- Proposition 2.1(ii) applied directly to the concrete universal Poisson gauge model on
`universalDomain sc`: any $C^2$ locally invertible Seiberg-Witten image of the universal model
satisfies $\tilde{\mathcal{B}}_b{}^{de}(\tilde{A}) = f^{de}_b$ whenever
$A(\tilde{A}) \in \mathrm{universalDomain}(sc)$. -/
theorem bianchiTensorB_sw_universal_eq_structureConstants
    (sc : LieStructureConstants d)
    (toTilde invTilde : (Fin d → ℝ) → (Fin d → ℝ))
    (A_tilde : Fin d → ℝ)
    (hdom : invTilde A_tilde ∈ universalDomain sc)
    (hinv_c2 : ∀ s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ invTilde A' s) A_tilde)
    (hto_diff : ∀ m : Fin d, DifferentiableAt ℝ (fun A ↦ toTilde A m) (invTilde A_tilde))
    (h_rt : toTilde (invTilde A_tilde) = A_tilde)
    (h_comp : ∀ᶠ B in nhds (invTilde A_tilde), invTilde (toTilde B) = B)
    (b d' e : Fin d) :
    bianchiTensorB (swTransformedRho (universalRho sc) invTilde)
      (swTransformedRhoInv (universalRhoInv sc (universalGamma sc)) toTilde invTilde)
      A_tilde b d' e = sc.f d' e b :=
  bianchiTensorB_eq_structureConstants_of_seibergWitten sc (universalRho sc)
    (universalRhoInv sc (universalGamma sc)) toTilde invTilde A_tilde
    (universal_bianchiTensorB_eq_structureConstants sc hdom)
    (fun s b' ↦ differentiableAt_universalRho sc (invTilde A_tilde) s b')
    hinv_c2 hto_diff h_rt h_comp b d' e

end SeibergWittenMaps

end Papers.arxiv_2304_04857
