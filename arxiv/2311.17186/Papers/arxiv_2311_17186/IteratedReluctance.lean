module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17186.TriAugmentedStep

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Iterated Augmented Hypernetworks of Arbitrarily High Reluctance Order

Formalizes the iterated tower of finite type-consistent order-$2$ hypernetworks
(`Hypernetwork.iteratedReluctantNet`) supporting locally asymptotically stable reluctant
synchrony-breaking steady-state branches of every odd integer order $2m + 1 \in \{3, 5, 7, \dots\}$,
and hence of arbitrarily high reluctance order, under standard Lean axioms from Section 5 (Remark 6)
of Sören von der Gracht, Eddie Nijholt, and Bob Rink, *Higher order interactions lead to
"reluctant" synchrony breaking* (`arXiv:2311.17186v2`).

## Main declarations

- **Iterated hypernetwork tower**:
  `Hypernetwork.IterNode`, `Hypernetwork.IterEdge`, `Hypernetwork.iterTopNode`,
  `Hypernetwork.iteratedReluctantNet`, `Hypernetwork.iterVRel`, `Hypernetwork.iterHRel`,
  `Hypernetwork.isTypeConsistent_iteratedReluctantNet`,
  `Hypernetwork.maxOrder_iteratedReluctantNet`.
- **Admissible iterated vector fields and explicit steady-state branches**:
  `Hypernetwork.iteratedAuxF`, `Hypernetwork.iteratedParamResponse`,
  `Hypernetwork.iteratedParamField`, `Hypernetwork.isAdmissibleParamScalarField_iteratedParamField`,
  `Hypernetwork.iteratedBranch`, `Hypernetwork.contDiff_iteratedBranch`.
- **Main theorems on odd-order and arbitrarily high-order stable reluctant synchrony breaking**:
  `Hypernetwork.exists_stable_reluctantBranch_oddOrder`,
  `Hypernetwork.exists_hypernetwork_reluctantOrder_gt`.

## Source correspondence

- Section 5 Remark `\label{remk:secondclosing}` (`main.tex`,
  lines 1048–1114), specifically the iterated hypernetwork design realizing stable reluctant
  synchrony breaking of orders $p = 3, 5, 7, \dots$ and arbitrarily high reluctance order
  (lines 1089–1114):
  `Hypernetwork.iteratedReluctantNet`, `Hypernetwork.iteratedParamField`,
  `Hypernetwork.iteratedBranch`, `Hypernetwork.exists_stable_reluctantBranch_oddOrder`,
  `Hypernetwork.exists_hypernetwork_reluctantOrder_gt`.

## Formalization Notes

None.
-/

public section

open Filter Finset Asymptotics Set Metric
open scoped ContDiff Topology BigOperators

namespace Papers.arxiv_2311_17186.Hypernetwork

/-! ### 1. Explicit Iterated Tower & Arbitrarily High Reluctance Order -/

section IteratedTower

/-- Vertex carrier of the `m`-fold three-node augmented hypernetwork tower (`3 + 3 * m` vertices):
`IterNode 0 = Fin 3` and `IterNode (m + 1) = TriAugNode (IterNode m)`. -/
@[expose]
def IterNode : ℕ → Type
  | 0 => Fin 3
  | m + 1 => TriAugNode (IterNode m)

/-- Decidable equality on `IterNode m`. -/
instance instDecidableEqIterNode : ∀ m : ℕ, DecidableEq (IterNode m)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | m + 1 => @instDecidableEqSum (IterNode m) (Fin 3) (instDecidableEqIterNode m) inferInstance

/-- Finite enumeration instance on `IterNode m`. -/
instance instFintypeIterNode : ∀ m : ℕ, Fintype (IterNode m)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | m + 1 => @instFintypeSum (IterNode m) (Fin 3) (instFintypeIterNode m) inferInstance

/-- Exact vertex cardinality `3 + 3 * m` of `IterNode m`. -/
@[simp] theorem card_iterNode : ∀ m : ℕ, Fintype.card (IterNode m) = 3 + 3 * m
  | 0 => by rfl
  | m + 1 => by
      change Fintype.card (IterNode m ⊕ Fin 3) = 3 + 3 * (m + 1)
      rw [Fintype.card_sum, card_iterNode m, Fintype.card_fin]; omega

/-- Hyperedge carrier of the `m`-fold three-node augmented hypernetwork tower. -/
@[expose]
def IterEdge : ℕ → Type
  | 0 => FirstExEdge
  | m + 1 => TriAugEdge (IterEdge m)

/-- Decidable equality on `IterEdge m`. -/
instance instDecidableEqIterEdge : ∀ m : ℕ, DecidableEq (IterEdge m)
  | 0 => inferInstanceAs (DecidableEq FirstExEdge)
  | m + 1 => @instDecidableEqSum (IterEdge m) (Fin 3 ⊕ (Fin 3 × Fin 3))
      (instDecidableEqIterEdge m) inferInstance

/-- Finite enumeration instance on `IterEdge m`. -/
instance instFintypeIterEdge : ∀ m : ℕ, Fintype (IterEdge m)
  | 0 => inferInstanceAs (Fintype FirstExEdge)
  | m + 1 => @instFintypeSum (IterEdge m) (Fin 3 ⊕ (Fin 3 × Fin 3))
      (instFintypeIterEdge m) inferInstance

/-- Top-layer triple of same-type vertices in `IterNode m`: the three core vertices at `m = 0` and
the three newest auxiliary vertices `Sum.inr s` at stage `m + 1`. -/
@[expose]
def iterTopNode : ∀ m : ℕ, Fin 3 → IterNode m
  | 0 => id
  | _ + 1 => Sum.inr

/-- Injectivity of `iterTopNode m`. -/
theorem iterTopNode_injective : ∀ m : ℕ, Function.Injective (iterTopNode m)
  | 0 => Function.injective_id
  | _ + 1 => Sum.inr_injective

/-- Concrete `m`-fold three-node augmented hypernetwork tower starting from `firstExCore`. -/
@[expose]
def iteratedReluctantNet : ∀ m : ℕ, Hypernetwork (IterNode m) (IterEdge m)
  | 0 => firstExCore
  | m + 1 => (iteratedReluctantNet m).triAugmented (iterTopNode m)

/-- Vertex-type equivalence relation on `IterNode m`. -/
@[expose]
def iterVRel : ∀ m : ℕ, Setoid (IterNode m)
  | 0 => ⊤
  | m + 1 => triAugVRel (iterVRel m)

/-- Hyperedge-type equivalence relation on `IterEdge m`. -/
@[expose]
def iterHRel : ∀ m : ℕ, Setoid (IterEdge m)
  | 0 => firstExHRel
  | m + 1 => triAugHRel (iterHRel m)

/-- The three designated top-layer vertices share a common vertex type at every stage `m : ℕ`. -/
theorem iterVRel_iterTopNode : ∀ (m : ℕ) (i j : Fin 3),
    iterVRel m (iterTopNode m i) (iterTopNode m j)
  | 0, _, _ => trivial
  | m + 1, i, j => triAugVRel_inr_inr (iterVRel m) i j

/-- Type consistency of `iteratedReluctantNet m` at every stage `m : ℕ`. -/
theorem isTypeConsistent_iteratedReluctantNet :
    ∀ m : ℕ, (iteratedReluctantNet m).IsTypeConsistent (iterVRel m) (iterHRel m)
  | 0 => isTypeConsistent_firstExCore
  | m + 1 => isTypeConsistent_triAugmented (isTypeConsistent_iteratedReluctantNet m)
      (iterVRel_iterTopNode m)

private theorem maxOrder_firstExCore : firstExCore.maxOrder = 1 := by
  refine le_antisymm ?_ (firstExCore.order_le_maxOrder (0, 0))
  rw [maxOrder_def]; exact Finset.sup_le fun _ _ ↦ le_rfl

/-- For every `m ≥ 1`, `iteratedReluctantNet m` has maximum hyperedge order `2`. -/
theorem maxOrder_iteratedReluctantNet : ∀ {m : ℕ}, 1 ≤ m → (iteratedReluctantNet m).maxOrder = 2
  | 0, hm => absurd hm (by decide)
  | 1, _ => by
      change (firstExCore.triAugmented id).maxOrder = 2
      rw [maxOrder_triAugmented, maxOrder_firstExCore]; decide
  | m + 2, _ => by
      change ((iteratedReluctantNet (m + 1)).triAugmented (iterTopNode (m + 1))).maxOrder = 2
      rw [maxOrder_triAugmented, maxOrder_iteratedReluctantNet (Nat.succ_pos m)]; decide

/-- Explicit smooth pair-symmetric auxiliary response
$F_{\mathrm{iter}}(Z, (p_0, p_1, p_2), \lambda) = -Z + 10\lambda + (p_{0,1} + p_{1,1} + p_{2,1}) +
(p_{0,1} p_{0,2}^2 + p_{1,1} p_{1,2}^2 + p_{2,1} p_{2,2}^2)$ with linear coefficients
$(a, b, c, d) = (-1, 1, 0, 10)$, vertical derivative $-1 < 0$, and cubic Vandermonde splitting. -/
def iteratedAuxF (q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ) : ℝ :=
  -q.1 + 10 * q.2.2 + (q.2.1.1.1 + q.2.1.2.1.1 + q.2.1.2.2.1) +
    (q.2.1.1.1 * q.2.1.1.2 ^ 2 + q.2.1.2.1.1 * q.2.1.2.1.2 ^ 2 +
      q.2.1.2.2.1 * q.2.1.2.2.2 ^ 2)

/-- Evaluation of `iteratedAuxF`. -/
@[simp, grind =] theorem iteratedAuxF_apply (Z : ℝ) (p₀ p₁ p₂ : ℝ × ℝ) (lam : ℝ) :
    iteratedAuxF (Z, (p₀, p₁, p₂), lam) =
      -Z + 10 * lam + (p₀.1 + p₁.1 + p₂.1) +
        (p₀.1 * p₀.2 ^ 2 + p₁.1 * p₁.2 ^ 2 + p₂.1 * p₂.2 ^ 2) := by rfl

/-- Smoothness (`C^∞`) of `iteratedAuxF`. -/
theorem contDiff_iteratedAuxF : ContDiff ℝ ∞ iteratedAuxF := by
  change ContDiff ℝ ∞ (fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦
    -q.1 + 10 * q.2.2 + (q.2.1.1.1 + q.2.1.2.1.1 + q.2.1.2.2.1) +
      (q.2.1.1.1 * q.2.1.1.2 ^ 2 + q.2.1.2.1.1 * q.2.1.2.1.2 ^ 2 +
        q.2.1.2.2.1 * q.2.1.2.2.2 ^ 2))
  have hp : ContDiff ℝ ∞ (fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ q.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hlam : ContDiff ℝ ∞ (fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ ↦ q.2.2) :=
    contDiff_snd.comp contDiff_snd
  have h01 := contDiff_fst.comp (contDiff_fst.comp hp)
  have h02 := contDiff_snd.comp (contDiff_fst.comp hp)
  have h11 := contDiff_fst.comp (contDiff_fst.comp (contDiff_snd.comp hp))
  have h12 := contDiff_snd.comp (contDiff_fst.comp (contDiff_snd.comp hp))
  have h21 := contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp hp))
  have h22 := contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp hp))
  exact (((contDiff_fst.neg.add (contDiff_const.mul hlam)).add ((h01.add h11).add h21)).add
    (((h01.mul (h02.pow 2)).add (h11.mul (h12.pow 2))).add (h21.mul (h22.pow 2))))

/-- Pair-permutation symmetry of `iteratedAuxF` at every parameter `lam : ℝ`. -/
theorem isFirstExPairSymmetric_iteratedAuxF (lam : ℝ) :
    IsFirstExPairSymmetric (fun p ↦ iteratedAuxF (p.1, p.2, lam)) := by
  rw [isFirstExPairSymmetric_iff]; intro Y p₀ p₁ p₂
  simp only [iteratedAuxF_apply]; exact ⟨by ring, by ring⟩

/-- Concrete parametric response family on `iteratedReluctantNet m` built from `firstExWitnessG` at
the core (`m = 0`) and `iteratedAuxF` at every augmenting layer (`m + 1`). -/
def iteratedParamResponse : ∀ m : ℕ, (iteratedReluctantNet m).ScalarParamResponseFamily
  | 0 => firstExCoreParamResponse firstExWitnessG
  | m + 1 => triAugParamResponse (iteratedReluctantNet m) (iterTopNode m)
      (iteratedParamResponse m) iteratedAuxF

/-- Concrete admissible parametric scalar vector field on `iteratedReluctantNet m`. -/
def iteratedParamField (m : ℕ) : (IterNode m → ℝ) → ℝ → (IterNode m → ℝ) :=
  (iteratedReluctantNet m).paramScalarField (iteratedParamResponse m)

/-- Step identity relating `iteratedParamField (m + 1)` to `triAugParamScalarField`. -/
theorem iteratedParamField_succ (m : ℕ) :
    iteratedParamField (m + 1) =
      triAugParamScalarField (iteratedReluctantNet m) (iterTopNode m)
        (iteratedParamResponse m) iteratedAuxF := by
  rw [triAugParamScalarField_def]; rfl

private theorem isSmoothParamScalarResponse_iteratedParamResponse :
    ∀ m : ℕ, (iteratedReluctantNet m).IsSmoothParamScalarResponse (iteratedParamResponse m)
  | 0 => isSmoothParamScalarResponse_firstExCoreParamResponse contDiff_firstExWitnessG
  | m + 1 => isSmoothParamScalarResponse_triAugParamResponse (iterTopNode m)
      (isSmoothParamScalarResponse_iteratedParamResponse m) contDiff_iteratedAuxF

private theorem isParamScalarSymmetricResponse_iteratedParamResponse :
    ∀ m : ℕ, (iteratedReluctantNet m).IsParamScalarSymmetricResponse
      (iterVRel m) (iterHRel m) (isTypeConsistent_iteratedReluctantNet m)
      (iteratedParamResponse m)
  | 0 => isParamScalarSymmetricResponse_firstExCoreParamResponse firstExWitnessG
  | m + 1 => isParamScalarSymmetricResponse_triAugParamResponse
      (isTypeConsistent_iteratedReluctantNet m) (iterVRel_iterTopNode m)
      (isParamScalarSymmetricResponse_iteratedParamResponse m) isFirstExPairSymmetric_iteratedAuxF

/-- Full parametric hypernetwork admissibility of `iteratedParamField m` on
`iteratedReluctantNet m` at every stage `m : ℕ`. -/
theorem isAdmissibleParamScalarField_iteratedParamField (m : ℕ) :
    (iteratedReluctantNet m).IsAdmissibleParamScalarField (iterVRel m) (iterHRel m)
      (isTypeConsistent_iteratedReluctantNet m) (iteratedParamField m) := by
  exact ⟨iteratedParamResponse m, isParamScalarSymmetricResponse_iteratedParamResponse m,
    isSmoothParamScalarResponse_iteratedParamResponse m, rfl⟩

private noncomputable def lamCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 3, by norm_num, by norm_num⟩

private noncomputable def lamCutoff (lam : ℝ) : ℝ := lamCutoffBump lam * lam

private theorem contDiff_lamCutoff : ContDiff ℝ ∞ lamCutoff :=
  lamCutoffBump.contDiff.mul contDiff_id

private theorem lamCutoff_eq_self {lam : ℝ} (hlam : |lam| ≤ 1 / 4) : lamCutoff lam = lam := by
  have hmem : lam ∈ closedBall (0 : ℝ) lamCutoffBump.rIn := by
    rw [mem_closedBall, Real.dist_eq, sub_zero]; exact hlam
  simp [lamCutoff, lamCutoffBump.one_of_mem_closedBall hmem]

private theorem abs_lamCutoff_lt_half (lam : ℝ) : |lamCutoff lam| < 1 / 2 := by
  by_cases hdist : lamCutoffBump.rOut ≤ dist lam 0
  · simp [lamCutoff, lamCutoffBump.zero_of_le_dist hdist]
  · push Not at hdist; rw [Real.dist_eq, sub_zero] at hdist
    rw [lamCutoff, abs_mul, abs_of_nonneg lamCutoffBump.nonneg]
    have hmul := mul_le_mul_of_nonneg_right (lamCutoffBump.le_one (x := lam)) (abs_nonneg lam)
    have hrOut : lamCutoffBump.rOut = 1 / 3 := rfl
    linarith

private noncomputable def iterCoreRoot (lam : ℝ) : Fin 3 → ℝ :=
  let r := lam / (1 - lam)
  ![r, -lam - r, (lam + (-lam - r)) / (2 - lam)]

private noncomputable def iteratedAuxSolve (p₀ p₁ p₂ : ℝ × ℝ) (lam : ℝ) : ℝ :=
  10 * lam + (p₀.1 + p₁.1 + p₂.1) + (p₀.1 * p₀.2 ^ 2 + p₁.1 * p₁.2 ^ 2 + p₂.1 * p₂.2 ^ 2)

/-- Globally smooth steady-state branch `iteratedBranch m : ℝ → IterNode m → ℝ` (`m : ℕ`) built
from the cut-off reluctant core branch at `m = 0` and exact auxiliary fiber equilibria at each
augmenting step `m + 1`. -/
noncomputable def iteratedBranch : ∀ m : ℕ, ℝ → IterNode m → ℝ
  | 0 => fun lam ↦ iterCoreRoot (lamCutoff lam)
  | m + 1 => fun lam ↦
      let x := iteratedBranch m lam
      let u : Fin 3 → ℝ := fun i ↦ x (iterTopNode m i)
      Sum.elim x
        ![iteratedAuxSolve (u 0, u 1) (u 1, u 2) (u 2, u 0) lam,
          iteratedAuxSolve (u 0, u 2) (u 1, u 0) (u 2, u 1) lam,
          iteratedAuxSolve (u 0, u 1) (u 1, u 0) (u 0, u 0) lam]

private theorem iteratedBranch_succ_top_zero (m : ℕ) (lam : ℝ) :
    iteratedBranch (m + 1) lam (iterTopNode (m + 1) 0) =
      let u := fun i ↦ iteratedBranch m lam (iterTopNode m i)
      iteratedAuxSolve (u 0, u 1) (u 1, u 2) (u 2, u 0) lam := rfl

private theorem iteratedBranch_succ_top_one (m : ℕ) (lam : ℝ) :
    iteratedBranch (m + 1) lam (iterTopNode (m + 1) 1) =
      let u := fun i ↦ iteratedBranch m lam (iterTopNode m i)
      iteratedAuxSolve (u 0, u 2) (u 1, u 0) (u 2, u 1) lam := rfl

private theorem iteratedBranch_succ_top_two (m : ℕ) (lam : ℝ) :
    iteratedBranch (m + 1) lam (iterTopNode (m + 1) 2) =
      let u := fun i ↦ iteratedBranch m lam (iterTopNode m i)
      iteratedAuxSolve (u 0, u 1) (u 1, u 0) (u 0, u 0) lam := rfl

private theorem iteratedBranch_succ_top_diff (m : ℕ) (lam : ℝ) :
    iteratedBranch (m + 1) lam (iterTopNode (m + 1) 0) -
        iteratedBranch (m + 1) lam (iterTopNode (m + 1) 1) =
      (iteratedBranch m lam (iterTopNode m 1) - iteratedBranch m lam (iterTopNode m 0)) *
      (iteratedBranch m lam (iterTopNode m 2) - iteratedBranch m lam (iterTopNode m 0)) *
      (iteratedBranch m lam (iterTopNode m 2) - iteratedBranch m lam (iterTopNode m 1)) := by
  rw [iteratedBranch_succ_top_zero, iteratedBranch_succ_top_one]
  dsimp only [iteratedAuxSolve]; ring

/-- Global `C^∞` smoothness of `iteratedBranch m` on `ℝ` for every `m : ℕ`. -/
theorem contDiff_iteratedBranch : ∀ m : ℕ, ContDiff ℝ ∞ (iteratedBranch m)
  | 0 => by
      have hd1 : ∀ lam : ℝ, 1 - lamCutoff lam ≠ 0 := fun lam ↦ by
        have := (abs_lt.mp (abs_lamCutoff_lt_half lam)).2; linarith
      have hd2 : ∀ lam : ℝ, 2 - lamCutoff lam ≠ 0 := fun lam ↦ by
        have := (abs_lt.mp (abs_lamCutoff_lt_half lam)).2; linarith
      have hx0 : ContDiff ℝ ∞ (fun lam : ℝ ↦ lamCutoff lam / (1 - lamCutoff lam)) :=
        contDiff_lamCutoff.div (contDiff_const.sub contDiff_lamCutoff) hd1
      have hx1 := contDiff_lamCutoff.neg.sub hx0
      have hx2 := (contDiff_lamCutoff.add hx1).div (contDiff_const.sub contDiff_lamCutoff) hd2
      rw [contDiff_pi]; intro i; fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
  | m + 1 => by
      have hx := contDiff_iteratedBranch m
      have hu : ∀ i : Fin 3, ContDiff ℝ ∞ (fun lam : ℝ ↦ iteratedBranch m lam (iterTopNode m i)) :=
        fun i ↦ (contDiff_apply ℝ (fun _ : IterNode m ↦ ℝ) (iterTopNode m i)).comp hx
      have hsolve : ∀ a₀ b₀ a₁ b₁ a₂ b₂ : Fin 3, ContDiff ℝ ∞ (fun lam : ℝ ↦
          iteratedAuxSolve
            (iteratedBranch m lam (iterTopNode m a₀), iteratedBranch m lam (iterTopNode m b₀))
            (iteratedBranch m lam (iterTopNode m a₁), iteratedBranch m lam (iterTopNode m b₁))
            (iteratedBranch m lam (iterTopNode m a₂), iteratedBranch m lam (iterTopNode m b₂))
            lam) := fun a₀ b₀ a₁ b₁ a₂ b₂ ↦
        (((contDiff_const.mul contDiff_id).add (((hu a₀).add (hu a₁)).add (hu a₂))).add
          ((((hu a₀).mul ((hu b₀).pow 2)).add ((hu a₁).mul ((hu b₁).pow 2))).add
            ((hu a₂).mul ((hu b₂).pow 2))))
      rw [contDiff_pi]; rintro (v | s)
      · exact (contDiff_apply ℝ (fun _ : IterNode m ↦ ℝ) v).comp hx
      · fin_cases s
        · exact hsolve 0 1 1 2 2 0
        · exact hsolve 0 2 1 0 2 1
        · exact hsolve 0 1 1 0 0 0

/-- The branch `iteratedBranch m` vanishes at the bifurcation point `λ = 0`. -/
@[simp] theorem iteratedBranch_zero : ∀ m : ℕ, iteratedBranch m 0 = 0
  | 0 => by
      ext i; simp only [Pi.zero_apply]
      have hc0 : lamCutoff 0 = 0 := lamCutoff_eq_self (by norm_num)
      fin_cases i <;> simp [iteratedBranch, iterCoreRoot, hc0]
  | m + 1 => by
      ext w; change iteratedBranch (m + 1) 0 w = 0
      rcases w with v | s
      · change iteratedBranch m 0 v = 0; rw [iteratedBranch_zero m]; rfl
      · have hm0 : ∀ i : Fin 3, iteratedBranch m 0 (iterTopNode m i) = 0 := fun i ↦ by
          rw [iteratedBranch_zero m]; rfl
        dsimp only [iteratedBranch, Sum.elim_inr]
        fin_cases s <;> simp [hm0, iteratedAuxSolve]

private theorem iteratedBranch_equilibrium :
    ∀ (m : ℕ) {lam : ℝ}, |lam| ≤ 1 / 4 → iteratedParamField m (iteratedBranch m lam) lam = 0
  | 0, lam, hlam => by
      have hc : lamCutoff lam = lam := lamCutoff_eq_self hlam
      have hd1 : 1 - lam ≠ 0 := by have := abs_le.mp hlam; linarith
      have hd2 : 2 - lam ≠ 0 := by have := abs_le.mp hlam; linarith
      ext i
      change firstExCore.paramScalarField (firstExCoreParamResponse firstExWitnessG)
        (iterCoreRoot (lamCutoff lam)) lam i = 0
      rw [hc]
      fin_cases i
      · change firstExCore.paramScalarField _ _ _ 0 = 0
        rw [firstExCore_paramScalarField_zero, firstExWitnessG_apply]
        simp [iterCoreRoot]; field_simp [hd1]; ring
      · change firstExCore.paramScalarField _ _ _ 1 = 0
        rw [firstExCore_paramScalarField_one, firstExWitnessG_apply]
        simp [iterCoreRoot]; field_simp [hd1]; ring
      · change firstExCore.paramScalarField _ _ _ 2 = 0
        rw [firstExCore_paramScalarField_two, firstExWitnessG_apply]
        simp [iterCoreRoot]; field_simp [hd1, hd2]; ring
  | m + 1, lam, hlam => by
      ext w; change iteratedParamField (m + 1) (iteratedBranch (m + 1) lam) lam w = 0
      rw [iteratedParamField_succ]; dsimp only [iteratedBranch]
      rcases w with v | s
      · rw [triAugParamScalarField_inl]
        change iteratedParamField m (iteratedBranch m lam) lam v = 0
        rw [iteratedBranch_equilibrium m hlam]; rfl
      · fin_cases s
        · change triAugParamScalarField _ _ _ _ _ _ (Sum.inr 0) = 0
          rw [triAugParamScalarField_inr_zero]
          simp [iteratedAuxSolve]; ring
        · change triAugParamScalarField _ _ _ _ _ _ (Sum.inr 1) = 0
          rw [triAugParamScalarField_inr_one]
          simp [iteratedAuxSolve]; ring
        · change triAugParamScalarField _ _ _ _ _ _ (Sum.inr 2) = 0
          rw [triAugParamScalarField_inr_two]
          simp [iteratedAuxSolve]; ring

private theorem isAsympStable_core_reluctant {lam : ℝ} (hpos : 0 < lam) (hle : lam ≤ 1 / 4) :
    ODE.IsAsympStableEquilibrium
      (fun x ↦ iteratedParamField 0 x lam) (iteratedBranch 0 lam) := by
  have habs : |lam| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, hle⟩
  have heq0 : iteratedParamField 0 (iteratedBranch 0 lam) lam = 0 :=
    iteratedBranch_equilibrium 0 habs
  have hc : lamCutoff lam = lam := lamCutoff_eq_self habs
  let v : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ iteratedParamField 0 x lam
  let xStar : Fin 3 → ℝ := iteratedBranch 0 lam
  have hv_c1 : ContDiff ℝ 1 v :=
    (((isSmoothParamScalarResponse_iteratedParamResponse 0).slice lam).contDiff_scalarField).of_le
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  have hv0_eq : ∀ x : Fin 3 → ℝ, v x 0 = (-1 + lam) * x 0 + lam := fun x ↦ by
    change firstExCore.paramScalarField (firstExCoreParamResponse firstExWitnessG) x lam 0 = _
    rw [firstExCore_paramScalarField_zero, firstExWitnessG_apply]; simp; ring
  have hv1_eq : ∀ x : Fin 3 → ℝ,
      v x 1 = -x 0 - (x 0) ^ 2 + lam + lam * x 1 + (x 1) ^ 2 := fun x ↦ by
    change firstExCore.paramScalarField (firstExCoreParamResponse firstExWitnessG) x lam 1 = _
    rw [firstExCore_paramScalarField_one, firstExWitnessG_apply]; simp; ring
  have hv2_eq : ∀ x : Fin 3 → ℝ, v x 2 = (-2 + lam) * x 2 + x 1 + lam := fun x ↦ by
    change firstExCore.paramScalarField (firstExCoreParamResponse firstExWitnessG) x lam 2 = _
    rw [firstExCore_paramScalarField_two, firstExWitnessG_apply]; simp; ring
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 3)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 3)
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 3)
  have hfd0 : HasFDerivAt (fun x ↦ v x 0) ((-1 + lam) • p0) xStar := by
    refine (((p0.hasFDerivAt.const_mul (-1 + lam)).add_const lam).congr_of_eventuallyEq
      (Eventually.of_forall hv0_eq)).congr_fderiv ?_
    ext u; simp [p0]
  have hfd1 : HasFDerivAt (fun x ↦ v x 1)
      ((-1 - 2 * xStar 0) • p0 + (lam + 2 * xStar 1) • p1) xStar := by
    have ht0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ -x 0 - (x 0) ^ 2 + lam)
        ((-1 - 2 * xStar 0) • p0) xStar := by
      refine ((p0.hasFDerivAt.neg.sub (p0.hasFDerivAt.pow 2)).add_const lam).congr_fderiv ?_
      ext u; simp [p0]; ring
    have ht1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ lam * x 1 + (x 1) ^ 2)
        ((lam + 2 * xStar 1) • p1) xStar := by
      refine ((p1.hasFDerivAt.const_mul lam).add (p1.hasFDerivAt.pow 2)).congr_fderiv ?_
      ext u; simp [p1]; ring
    exact (ht0.add ht1).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp only [Pi.add_apply, hv1_eq]; ring)
  have hfd2 : HasFDerivAt (fun x ↦ v x 2) (p1 + (-2 + lam) • p2) xStar := by
    refine (((p2.hasFDerivAt.const_mul (-2 + lam)).add p1.hasFDerivAt).add_const
      lam).congr_of_eventuallyEq (Eventually.of_forall hv2_eq) |>.congr_fderiv ?_
    ext u; simp [p1, p2, add_comm]
  refine ODE.isAsympStableEquilibrium_of_lowerTriangular_neg hv_c1 heq0 ?_ ?_
  · intro i j hij
    fin_cases i
    · change fderiv ℝ (fun x ↦ v x 0) xStar (Pi.single j 1) = 0
      have hj0 : (0 : Fin 3) ≠ j := hij.ne
      rw [hfd0.fderiv]; simp [p0, hj0]
    · change fderiv ℝ (fun x ↦ v x 1) xStar (Pi.single j 1) = 0
      have hj0 : (0 : Fin 3) ≠ j := by omega
      have hj1 : (1 : Fin 3) ≠ j := hij.ne
      rw [hfd1.fderiv]; simp [p0, p1, hj0, hj1]
    · fin_cases j <;> exact absurd hij (by decide)
  · intro i; fin_cases i
    · change fderiv ℝ (fun x ↦ v x 0) xStar (Pi.single 0 1) < 0
      rw [hfd0.fderiv]; simp [p0]; linarith
    · change fderiv ℝ (fun x ↦ v x 1) xStar (Pi.single 1 1) < 0
      rw [hfd1.fderiv]
      have hx1_val : xStar 1 = -lam - lam / (1 - lam) := by
        change iterCoreRoot (lamCutoff lam) 1 = _; rw [hc]; rfl
      have hdiv_pos : 0 < lam / (1 - lam) := div_pos hpos (by linarith)
      simp only [add_apply, smul_apply, p0, p1,
        ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Pi.single_eq_same, smul_eq_mul, mul_zero, zero_add, mul_one, hx1_val]
      linarith
    · change fderiv ℝ (fun x ↦ v x 2) xStar (Pi.single 2 1) < 0
      rw [hfd2.fderiv]; simp [p1, p2]; linarith

private theorem isAsympStable_iteratedBranch :
    ∀ (m : ℕ) {lam : ℝ}, 0 < lam → lam ≤ 1 / 4 →
      ODE.IsAsympStableEquilibrium
        (fun w ↦ iteratedParamField m w lam) (iteratedBranch m lam)
  | 0, _, hpos, hle => isAsympStable_core_reluctant hpos hle
  | m + 1, lam, hpos, hle => by
      rw [iteratedParamField_succ]
      have habs : |lam| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, hle⟩
      have hx0 : iteratedParamField m (iteratedBranch m lam) lam = 0 :=
        iteratedBranch_equilibrium m habs
      let xStar := iteratedBranch m lam
      let u : Fin 3 → ℝ := fun i ↦ xStar (iterTopNode m i)
      let zStar : Fin 3 → ℝ :=
        ![iteratedAuxSolve (u 0, u 1) (u 1, u 2) (u 2, u 0) lam,
          iteratedAuxSolve (u 0, u 2) (u 1, u 0) (u 2, u 1) lam,
          iteratedAuxSolve (u 0, u 1) (u 1, u 0) (u 0, u 0) lam]
      have hderiv_eq : ∀ s : Fin 3,
          deriv (fun y ↦ triAugFiberMap (iterTopNode m) iteratedAuxF lam s (xStar, y))
            (zStar s) = -1 := fun s ↦ by
        let C := triAugFiberMap (iterTopNode m) iteratedAuxF lam s (xStar, 0)
        have hd : HasDerivAt (fun y : ℝ ↦ -y + C) (-1) (zStar s) :=
          (hasDerivAt_id (zStar s)).neg.add_const C
        exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          simp only [C, triAugFiberMap_apply, iteratedAuxF_apply]; ring)).deriv
      have hz0 : ∀ s : Fin 3,
          triAugFiberMap (iterTopNode m) iteratedAuxF lam s (xStar, zStar s) = 0 := fun s ↦ by
        fin_cases s
        · change triAugFiberMap (iterTopNode m) iteratedAuxF lam 0 (xStar, zStar 0) = 0
          simp [zStar, u, iteratedAuxSolve]; ring
        · change triAugFiberMap (iterTopNode m) iteratedAuxF lam 1 (xStar, zStar 1) = 0
          simp [zStar, u, iteratedAuxSolve]; ring
        · change triAugFiberMap (iterTopNode m) iteratedAuxF lam 2 (xStar, zStar 2) = 0
          simp [zStar, u, iteratedAuxSolve]; ring
      exact (isAsympStableEquilibrium_triAugParamScalarField_iff
        (isSmoothParamScalarResponse_iteratedParamResponse m) contDiff_iteratedAuxF hx0 hz0
        (fun s ↦ by rw [hderiv_eq s]; norm_num)).mpr
        ⟨isAsympStable_iteratedBranch m hpos hle, fun s ↦ by rw [hderiv_eq s]; norm_num⟩

private theorem iterated_cubic_step {u₀ u₁ u₂ : ℝ → ℝ} {D₀ D₁ D₂ : ℝ}
    (hu₀ : (fun lam ↦ u₀ lam - D₀ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2)
    (hu₁ : (fun lam ↦ u₁ lam - D₁ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2)
    (hu₂ : (fun lam ↦ u₂ lam - D₂ * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) :
    ((fun lam ↦ iteratedAuxSolve (u₀ lam, u₁ lam) (u₁ lam, u₂ lam) (u₂ lam, u₀ lam) lam -
        (D₀ + D₁ + D₂ + 10) * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) ∧
    ((fun lam ↦ iteratedAuxSolve (u₀ lam, u₂ lam) (u₁ lam, u₀ lam) (u₂ lam, u₁ lam) lam -
        (D₀ + D₁ + D₂ + 10) * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) ∧
    ((fun lam ↦ iteratedAuxSolve (u₀ lam, u₁ lam) (u₁ lam, u₀ lam) (u₀ lam, u₀ lam) lam -
        (2 * D₀ + D₁ + 10) * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) := by
  have hsq_O1 : (fun lam : ℝ ↦ lam ^ 2) =O[𝓝 0] fun lam : ℝ ↦ lam := by
    simpa [sq, one_mul] using
      (continuousAt_id.isBigO).mul (isBigO_refl (fun lam : ℝ ↦ lam) (𝓝 0))
  have hlin_O1 : ∀ {u : ℝ → ℝ} {D : ℝ},
      ((fun lam ↦ u lam - D * lam) =O[𝓝 0] fun lam ↦ lam ^ 2) →
      (u =O[𝓝 0] fun lam ↦ lam) := fun {u D} hu ↦
    (((isBigO_refl (fun lam : ℝ ↦ lam) (𝓝 0)).const_mul_left D).add (hu.trans hsq_O1)).congr'
      (Eventually.of_forall fun lam ↦ by ring) EventuallyEq.rfl
  have h0_O1 := hlin_O1 hu₀; have h1_O1 := hlin_O1 hu₁; have h2_O1 := hlin_O1 hu₂
  have hcub_O2 : ∀ {p q : ℝ → ℝ}, (p =O[𝓝 0] fun lam ↦ lam) → (q =O[𝓝 0] fun lam ↦ lam) →
      ((fun lam ↦ p lam * q lam ^ 2) =O[𝓝 0] fun lam ↦ lam ^ 2) := fun {p q} hp hq ↦ by
    have hq2 : (fun lam ↦ q lam ^ 2) =O[𝓝 0] (fun lam ↦ lam ^ 2) :=
      (hq.mul hq).congr' (Eventually.of_forall fun lam ↦ (sq (q lam)).symm)
        (Eventually.of_forall fun lam ↦ (sq lam).symm)
    have h3 : (fun lam : ℝ ↦ lam * lam ^ 2) =O[𝓝 0] (fun lam : ℝ ↦ lam ^ 2) := by
      simpa [one_mul] using
        (continuousAt_id.isBigO).mul (isBigO_refl (fun lam : ℝ ↦ lam ^ 2) (𝓝 0))
    exact (hp.mul hq2).trans h3
  refine ⟨?_, ?_, ?_⟩
  · exact ((((hu₀.add hu₁).add hu₂).add (hcub_O2 h0_O1 h1_O1)).add
      ((hcub_O2 h1_O1 h2_O1).add (hcub_O2 h2_O1 h0_O1))).congr'
      (Eventually.of_forall fun lam ↦ by dsimp [iteratedAuxSolve]; ring) EventuallyEq.rfl
  · exact ((((hu₀.add hu₁).add hu₂).add (hcub_O2 h0_O1 h2_O1)).add
      ((hcub_O2 h1_O1 h0_O1).add (hcub_O2 h2_O1 h1_O1))).congr'
      (Eventually.of_forall fun lam ↦ by dsimp [iteratedAuxSolve]; ring) EventuallyEq.rfl
  · exact ((((hu₀.add hu₁).add hu₀).add (hcub_O2 h0_O1 h1_O1)).add
      ((hcub_O2 h1_O1 h0_O1).add (hcub_O2 h0_O1 h0_O1))).congr'
      (Eventually.of_forall fun lam ↦ by dsimp [iteratedAuxSolve]; ring) EventuallyEq.rfl

private theorem iteratedBranch_top_asymptotics :
    ∀ m : ℕ, 1 ≤ m →
      ∃ E₀ E₂ : ℝ, 0 < E₀ ∧ 0 < E₂ ∧ E₀ ≠ E₂ ∧
        ((fun lam ↦ iteratedBranch m lam (iterTopNode m 0) - E₀ * lam) =O[𝓝 0]
          fun lam ↦ lam ^ 2) ∧
        ((fun lam ↦ iteratedBranch m lam (iterTopNode m 1) - E₀ * lam) =O[𝓝 0]
          fun lam ↦ lam ^ 2) ∧
        ((fun lam ↦ iteratedBranch m lam (iterTopNode m 2) - E₂ * lam) =O[𝓝 0]
          fun lam ↦ lam ^ 2) ∧
        HasAsymptoticPower
          (fun lam ↦ iteratedBranch m lam (iterTopNode m 0) -
            iteratedBranch m lam (iterTopNode m 1))
          ((2 * m + 1 : ℕ) : ℝ)
  | 0, hm => absurd hm (by decide)
  | 1, _ => by
      have hmem : {lam : ℝ | |lam| < 1 / 4} ∈ 𝓝 (0 : ℝ) :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 4)
      have hfrac1 : ContinuousAt (fun lam : ℝ ↦ 1 / (1 - lam)) 0 :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      have hfrac2 : ContinuousAt (fun lam : ℝ ↦ (-3 + lam) / (2 * (1 - lam) * (2 - lam))) 0 :=
        (continuousAt_const.add continuousAt_id).div
          (((continuousAt_const.mul (continuousAt_const.sub continuousAt_id))).mul
            (continuousAt_const.sub continuousAt_id)) (by norm_num)
      have hu₀ : (fun lam ↦ iteratedBranch 0 lam (iterTopNode 0 0) - 1 * lam) =O[𝓝 0]
          fun lam ↦ lam ^ 2 := by
        refine (hfrac1.isBigO.mul (isBigO_refl _ _)).congr' ?_
          (Eventually.of_forall fun lam ↦ one_mul (lam ^ 2))
        filter_upwards [hmem] with lam hlam
        have hc : lamCutoff lam = lam := lamCutoff_eq_self hlam.le
        have hd1 : 1 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
        change 1 / (1 - lam) * lam ^ 2 = iterCoreRoot (lamCutoff lam) 0 - 1 * lam
        rw [hc]; dsimp [iterCoreRoot]; field_simp [hd1]; ring
      have hu₁ : (fun lam ↦ iteratedBranch 0 lam (iterTopNode 0 1) - (-2) * lam) =O[𝓝 0]
          fun lam ↦ lam ^ 2 := by
        refine hu₀.neg_left.congr' ?_ EventuallyEq.rfl
        filter_upwards [hmem] with lam hlam
        have hc : lamCutoff lam = lam := lamCutoff_eq_self hlam.le
        change -(iterCoreRoot (lamCutoff lam) 0 - 1 * lam) =
          iterCoreRoot (lamCutoff lam) 1 - (-2) * lam
        rw [hc]; dsimp [iterCoreRoot]; ring
      have hu₂ : (fun lam ↦ iteratedBranch 0 lam (iterTopNode 0 2) - (-1 / 2 : ℝ) * lam) =O[𝓝 0]
          fun lam ↦ lam ^ 2 := by
        refine (hfrac2.isBigO.mul (isBigO_refl _ _)).congr' ?_
          (Eventually.of_forall fun lam ↦ one_mul (lam ^ 2))
        filter_upwards [hmem] with lam hlam
        have hc : lamCutoff lam = lam := lamCutoff_eq_self hlam.le
        have hd1 : 1 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
        have hd2 : 2 - lam ≠ 0 := by have := abs_lt.mp hlam; linarith
        change (-3 + lam) / (2 * (1 - lam) * (2 - lam)) * lam ^ 2 =
          iterCoreRoot (lamCutoff lam) 2 - (-1 / 2 : ℝ) * lam
        rw [hc]; dsimp [iterCoreRoot]; field_simp [hd1, hd2]; ring
      rcases iterated_cubic_step hu₀ hu₁ hu₂ with ⟨hz₀, hz₁, hz₂⟩
      refine ⟨17 / 2, 10, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
      · exact hz₀.congr' (Eventually.of_forall fun lam ↦ by
          change _ = iteratedBranch (0 + 1) lam (iterTopNode (0 + 1) 0) - (17 / 2) * lam
          rw [iteratedBranch_succ_top_zero 0]; ring) EventuallyEq.rfl
      · exact hz₁.congr' (Eventually.of_forall fun lam ↦ by
          change _ = iteratedBranch (0 + 1) lam (iterTopNode (0 + 1) 1) - (17 / 2) * lam
          rw [iteratedBranch_succ_top_one 0]; ring) EventuallyEq.rfl
      · exact hz₂.congr' (Eventually.of_forall fun lam ↦ by
          change _ = iteratedBranch (0 + 1) lam (iterTopNode (0 + 1) 2) - 10 * lam
          rw [iteratedBranch_succ_top_two 0]; ring) EventuallyEq.rfl
      · have hd10 : HasAsymptoticPower
            (fun lam ↦ iteratedBranch 0 lam (iterTopNode 0 1) -
              iteratedBranch 0 lam (iterTopNode 0 0)) 1 :=
          hasAsymptoticPower_one_of_sub_linear_isBigO_sq (by norm_num : (-3 : ℝ) ≠ 0)
            ((hu₁.sub hu₀).congr' (Eventually.of_forall fun lam ↦ by ring) EventuallyEq.rfl)
        have hd20 : HasAsymptoticPower
            (fun lam ↦ iteratedBranch 0 lam (iterTopNode 0 2) -
              iteratedBranch 0 lam (iterTopNode 0 0)) 1 :=
          hasAsymptoticPower_one_of_sub_linear_isBigO_sq (by norm_num : (-3 / 2 : ℝ) ≠ 0)
            ((hu₂.sub hu₀).congr' (Eventually.of_forall fun lam ↦ by ring) EventuallyEq.rfl)
        have hd21 : HasAsymptoticPower
            (fun lam ↦ iteratedBranch 0 lam (iterTopNode 0 2) -
              iteratedBranch 0 lam (iterTopNode 0 1)) 1 :=
          hasAsymptoticPower_one_of_sub_linear_isBigO_sq (by norm_num : (3 / 2 : ℝ) ≠ 0)
            ((hu₂.sub hu₁).congr' (Eventually.of_forall fun lam ↦ by ring) EventuallyEq.rfl)
        have hprod : HasAsymptoticPower
            (fun lam ↦ iteratedBranch 1 lam (iterTopNode 1 0) -
              iteratedBranch 1 lam (iterTopNode 1 1)) ((1 : ℝ) + 1 + 1) :=
          ((hd10.mul hd20).mul hd21).congr_eventuallyEq
            (Eventually.of_forall fun lam ↦ (iteratedBranch_succ_top_diff 0 lam).symm)
        simpa [show ((1 : ℝ) + 1 + 1) = ((2 * 1 + 1 : ℕ) : ℝ) by norm_num] using hprod
  | m + 2, _ => by
      let k := m + 1
      obtain ⟨E₀, E₂, hE₀_pos, hE₂_pos, hE_ne, hu₀, hu₁, hu₂, h01⟩ :=
        iteratedBranch_top_asymptotics k (Nat.succ_pos m)
      rcases iterated_cubic_step hu₀ hu₁ hu₂ with ⟨hz₀, hz₁, hz₂⟩
      let E'₀ : ℝ := 2 * E₀ + E₂ + 10
      let E'₂ : ℝ := 3 * E₀ + 10
      have hE'_ne : E'₀ ≠ E'₂ := fun heq ↦ hE_ne (by dsimp [E'₀, E'₂] at heq; linarith)
      have h1_lt : (1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) :=
        by exact_mod_cast (show 1 < 2 * k + 1 by omega)
      rcases asynchronyOrder_eq_add_two_of_reluctantTriple
          (u := fun lam i ↦ iteratedBranch k lam (iterTopNode k i))
          hu₀ hu₁ hu₂ hE_ne h1_lt h01 with ⟨_, _, _, _, _, hvand⟩
      refine ⟨E'₀, E'₂, by dsimp [E'₀]; linarith, by dsimp [E'₂]; linarith, hE'_ne,
        ?_, ?_, ?_, ?_⟩
      · exact hz₀.congr' (Eventually.of_forall fun lam ↦ by
          change _ = iteratedBranch (k + 1) lam (iterTopNode (k + 1) 0) - E'₀ * lam
          rw [iteratedBranch_succ_top_zero k]; dsimp only [E'₀]; ring) EventuallyEq.rfl
      · exact hz₁.congr' (Eventually.of_forall fun lam ↦ by
          change _ = iteratedBranch (k + 1) lam (iterTopNode (k + 1) 1) - E'₀ * lam
          rw [iteratedBranch_succ_top_one k]; dsimp only [E'₀]; ring) EventuallyEq.rfl
      · exact hz₂.congr' (Eventually.of_forall fun lam ↦ by
          change _ = iteratedBranch (k + 1) lam (iterTopNode (k + 1) 2) - E'₂ * lam
          rw [iteratedBranch_succ_top_two k]; dsimp only [E'₂]; ring) EventuallyEq.rfl
      · have hvand' : HasAsymptoticPower
            (fun lam ↦ iteratedBranch (k + 1) lam (iterTopNode (k + 1) 0) -
              iteratedBranch (k + 1) lam (iterTopNode (k + 1) 1))
            (((2 * k + 1 : ℕ) : ℝ) + 2) :=
          hvand.congr_eventuallyEq
            (Eventually.of_forall fun lam ↦ (iteratedBranch_succ_top_diff k lam).symm)
        have hexp_eq : ((2 * k + 1 : ℕ) : ℝ) + 2 = ((2 * (m + 2) + 1 : ℕ) : ℝ) := by
          dsimp [k]; push_cast; ring
        rwa [hexp_eq] at hvand'

/-- **Odd-order stable reluctant synchrony-breaking theorem**:
for every `m ≥ 1`, on the finite type-consistent order-$2$ hypernetwork `iteratedReluctantNet m`
(`3 + 3 * m` vertices), there exist a smooth admissible parametric scalar vector field `f`, two
distinct same-type vertices `w₀ ≠ w₁`, and a globally smooth steady-state branch `z` (`z 0 = 0`)
such that for small `λ > 0`, `z(λ)` is a locally asymptotically stable equilibrium of `f(·, λ)`
with `z(λ)_{w_0} ~ λ`, `z(λ)_{w_1} ~ λ`, and `z(λ)_{w_0} - z(λ)_{w_1} ~ λ^{2m + 1}`. -/
theorem exists_stable_reluctantBranch_oddOrder {m : ℕ} (hm : 1 ≤ m) :
    (iteratedReluctantNet m).maxOrder = 2 ∧
      ∃ (f : (IterNode m → ℝ) → ℝ → (IterNode m → ℝ)) (w₀ w₁ : IterNode m)
        (z : ℝ → IterNode m → ℝ),
        (iteratedReluctantNet m).IsAdmissibleParamScalarField (iterVRel m) (iterHRel m)
          (isTypeConsistent_iteratedReluctantNet m) f ∧
        w₀ ≠ w₁ ∧ iterVRel m w₀ w₁ ∧
        ContDiff ℝ ∞ z ∧ z 0 = 0 ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ), f (z lam) lam = 0) ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ), ODE.IsAsympStableEquilibrium (fun w ↦ f w lam) (z lam)) ∧
        HasAsymptoticPower (fun lam ↦ z lam w₀) 1 ∧
        HasAsymptoticPower (fun lam ↦ z lam w₁) 1 ∧
        HasAsymptoticPower (fun lam ↦ z lam w₀ - z lam w₁) ((2 * m + 1 : ℕ) : ℝ) := by
  obtain ⟨E₀, _, hE₀_pos, _, _, hu₀, hu₁, _, hdiff⟩ := iteratedBranch_top_asymptotics m hm
  have hIoo : Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (1 / 4), Iio_mem_nhds (by norm_num), fun x ⟨hx1, hx0⟩ ↦ ⟨hx0, hx1⟩⟩
  refine ⟨maxOrder_iteratedReluctantNet hm, iteratedParamField m, iterTopNode m 0, iterTopNode m 1,
    iteratedBranch m, isAdmissibleParamScalarField_iteratedParamField m,
    fun h ↦ absurd (iterTopNode_injective m h) (by decide),
    iterVRel_iterTopNode m 0 1, contDiff_iteratedBranch m, iteratedBranch_zero m, ?_, ?_,
    hasAsymptoticPower_one_of_sub_linear_isBigO_sq hE₀_pos.ne' hu₀,
    hasAsymptoticPower_one_of_sub_linear_isBigO_sq hE₀_pos.ne' hu₁, hdiff⟩
  · filter_upwards [hIoo] with lam hlam
    exact iteratedBranch_equilibrium m (abs_le.mpr ⟨by linarith [hlam.1], hlam.2.le⟩)
  · filter_upwards [hIoo] with lam hlam
    exact isAsympStable_iteratedBranch m hlam.1 hlam.2.le

private theorem reindexApply_cast_of_eq {V' H' : Type*} {N' : Hypernetwork V' H'} {w : V'}
    (U : N'.ScalarInput w) {e₁ e₂ : N'.IncomingEdge w} (heq : e₁ = e₂)
    {m : ℕ} (hm₁ : m = N'.order e₁.1) (hm₂ : m = N'.order e₂.1) (j : Fin m) :
    U e₁ (j.cast hm₁) = U e₂ (j.cast hm₂) := by subst heq; rfl

private def reindexHypernetwork {V V' H H' : Type*} (N : Hypernetwork V H)
    (eV : V ≃ V') (eH : H ≃ H') : Hypernetwork V' H' where
  order h' := N.order (eH.symm h')
  order_pos h' := N.order_pos (eH.symm h')
  source h' i := eV (N.source (eH.symm h') i)
  target h' := eV (N.target (eH.symm h'))

private def reindexIncomingEquiv {V V' H H' : Type*} (N : Hypernetwork V H)
    (eV : V ≃ V') (eH : H ≃ H') (v' : V') :
    N.IncomingEdge (eV.symm v') ≃ (reindexHypernetwork N eV eH).IncomingEdge v' where
  toFun h := ⟨eH h.1, by
    change eV (N.target (eH.symm (eH h.1))) = v'
    rw [eH.symm_apply_apply, h.2, eV.apply_symm_apply]⟩
  invFun h' := ⟨eH.symm h'.1, eV.injective (by rw [eV.apply_symm_apply]; exact h'.2)⟩
  left_inv h := by ext1; exact eH.symm_apply_apply h.1
  right_inv h' := by ext1; exact eH.apply_symm_apply h'.1

private theorem order_reindexIncomingEquiv {V V' H H' : Type*} (N : Hypernetwork V H)
    (eV : V ≃ V') (eH : H ≃ H') (v' : V') (h : N.IncomingEdge (eV.symm v')) :
    (reindexHypernetwork N eV eH).order (reindexIncomingEquiv N eV eH v' h).1 = N.order h.1 :=
  congr_arg N.order (eH.symm_apply_apply h.1)

private def pullbackReindexInput {V V' H H' : Type*} (N : Hypernetwork V H)
    (eV : V ≃ V') (eH : H ≃ H') (v' : V')
    (U' : (reindexHypernetwork N eV eH).ScalarInput v') : N.ScalarInput (eV.symm v') :=
  fun h i ↦ U' (reindexIncomingEquiv N eV eH v' h)
    (i.cast (order_reindexIncomingEquiv N eV eH v' h).symm)

private theorem pullbackReindexInput_edgeState {V V' H H' : Type*} (N : Hypernetwork V H)
    (eV : V ≃ V') (eH : H ≃ H') (y : V' → ℝ) (v' : V') :
    pullbackReindexInput N eV eH v'
        (fun h' ↦ (reindexHypernetwork N eV eH).scalarEdgeState y h'.1) =
      fun (h : N.IncomingEdge (eV.symm v')) ↦ N.scalarEdgeState (fun w ↦ y (eV w)) h.1 := by
  ext h i; simp only [pullbackReindexInput, scalarEdgeState_apply]
  have hsrc : ∀ (h' : H) (_ : h' = h.1) (hp : N.order h.1 = N.order h'),
      N.source h' (i.cast hp) = N.source h.1 i := by rintro _ rfl _; rfl
  exact congr_arg (y ∘ eV) (hsrc _ (eH.symm_apply_apply h.1) _)

private theorem isTypeConsistent_reindexHypernetwork {V V' H H' : Type*} {N : Hypernetwork V H}
    {vRel : Setoid V} {hRel : Setoid H} (hcons : N.IsTypeConsistent vRel hRel)
    (eV : V ≃ V') (eH : H ≃ H') :
    (reindexHypernetwork N eV eH).IsTypeConsistent
      (vRel.comap eV.symm) (hRel.comap eH.symm) where
  incoming_equiv {_ _} huv := by
    rcases hcons.incoming_equiv huv with ⟨α, hα⟩
    refine ⟨(reindexIncomingEquiv N eV eH _).symm.trans
      (α.trans (reindexIncomingEquiv N eV eH _)), fun h' ↦ ?_⟩
    change hRel (eH.symm h'.1) (eH.symm (eH (α ((reindexIncomingEquiv N eV eH _).symm h')).1))
    rw [eH.symm_apply_apply]; exact hα ((reindexIncomingEquiv N eV eH _).symm h')
  order_eq {_ _} hh := hcons.order_eq hh
  source_rel {_ _} hh i := by
    change vRel (eV.symm (eV (N.source _ i))) (eV.symm (eV (N.source _ _)))
    rw [eV.symm_apply_apply, eV.symm_apply_apply]; exact hcons.source_rel hh i

/-- **Arbitrarily high reluctance order theorem**:
for every threshold `M : ℝ`, there exist a finite type-consistent hypernetwork
`N : Hypernetwork (Fin n) (Fin e)` of maximum hyperedge order `2`, a smooth admissible parametric
scalar vector field `f`, two distinct same-type vertices `w₀ ≠ w₁`, a globally smooth steady-state
branch `z` (`z 0 = 0`), and a reluctance exponent `p > M` such that `z(λ)` is a locally
asymptotically stable equilibrium for small `λ > 0` with `z(λ)_{w_0} ~ λ`, `z(λ)_{w_1} ~ λ`, and
`z(λ)_{w_0} - z(λ)_{w_1} ~ λ^p`. -/
theorem exists_hypernetwork_reluctantOrder_gt (M : ℝ) :
    ∃ (n e : ℕ) (N : Hypernetwork (Fin n) (Fin e))
      (vRel : Setoid (Fin n)) (hRel : Setoid (Fin e))
      (hcons : N.IsTypeConsistent vRel hRel)
      (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (w₀ w₁ : Fin n)
      (z : ℝ → Fin n → ℝ) (p : ℝ),
      N.maxOrder = 2 ∧
      N.IsAdmissibleParamScalarField vRel hRel hcons f ∧
      w₀ ≠ w₁ ∧ vRel w₀ w₁ ∧
      ContDiff ℝ ∞ z ∧ z 0 = 0 ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ), f (z lam) lam = 0) ∧
      (∀ᶠ lam in 𝓝[>] (0 : ℝ), ODE.IsAsympStableEquilibrium (fun w ↦ f w lam) (z lam)) ∧
      HasAsymptoticPower (fun lam ↦ z lam w₀) 1 ∧
      HasAsymptoticPower (fun lam ↦ z lam w₁) 1 ∧
      M < p ∧
      HasAsymptoticPower (fun lam ↦ z lam w₀ - z lam w₁) p := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max M 1)
  let m : ℕ := k₀ + 1
  have hm : 1 ≤ m := Nat.succ_pos k₀
  have hp_gt : M < ((2 * m + 1 : ℕ) : ℝ) :=
    ((le_max_left M 1).trans_lt hk₀).trans (by exact_mod_cast (show k₀ < 2 * m + 1 by omega))
  obtain ⟨hmax, _, u₀, u₁, z₀, ⟨G₀, hG₀_sym, hG₀_sm, rfl⟩, hne₀, hrel₀, hcd₀, hz0₀, heq₀, hstab₀,
      hp0, hp1, hpdiff⟩ := exists_stable_reluctantBranch_oddOrder hm
  let n := Fintype.card (IterNode m); let e := Fintype.card (IterEdge m)
  let eV : IterNode m ≃ Fin n := Fintype.equivFin (IterNode m)
  let eH : IterEdge m ≃ Fin e := Fintype.equivFin (IterEdge m)
  let N₀ := iteratedReluctantNet m; let hcons₀ := isTypeConsistent_iteratedReluctantNet m
  have hcons := isTypeConsistent_reindexHypernetwork hcons₀ eV eH
  let G : (reindexHypernetwork N₀ eV eH).ScalarParamResponseFamily := fun v' p ↦
    G₀ (eV.symm v') (pullbackReindexInput N₀ eV eH v' p.1, p.2)
  have hG_sm : (reindexHypernetwork N₀ eV eH).IsSmoothParamScalarResponse G := by
    classical
    rw [isSmoothParamScalarResponse_iff]; intro v'
    refine (hG₀_sm.contDiff (eV.symm v')).comp (ContDiff.prodMk
      (contDiff_pi.mpr fun h ↦ contDiff_pi.mpr fun i ↦
        (contDiff_apply ℝ (fun _ : Fin _ ↦ ℝ)
          (i.cast (order_reindexIncomingEquiv N₀ eV eH v' h).symm)).comp ?_) contDiff_snd)
    exact (contDiff_apply ℝ
      (fun d : (reindexHypernetwork N₀ eV eH).IncomingEdge v' ↦
        Fin ((reindexHypernetwork N₀ eV eH).order d.1) → ℝ)
      (reindexIncomingEquiv N₀ eV eH v' h)).comp contDiff_fst
  have hG_sym : (reindexHypernetwork N₀ eV eH).IsParamScalarSymmetricResponse
      ((iterVRel m).comap eV.symm) ((iterHRel m).comap eH.symm) hcons G := by
    rw [isParamScalarSymmetricResponse_iff]; intro v' w' hvw α' hα' U' lam
    let incV := reindexIncomingEquiv N₀ eV eH v'; let incW := reindexIncomingEquiv N₀ eV eH w'
    let α : N₀.IncomingEdge (eV.symm v') ≃ N₀.IncomingEdge (eV.symm w') :=
      incV.trans (α'.trans incW.symm)
    have hα_apply : ∀ h, α' (incV h) = incW (α h) := fun h ↦ by simp [α]
    have hα : ∀ h, iterHRel m h.1 (α h).1 := fun h ↦ by
      have hr : iterHRel m (eH.symm (incV h).1) (eH.symm (α' (incV h)).1) := hα' (incV h)
      rw [hα_apply h] at hr; simpa [incV, incW, reindexIncomingEquiv] using hr
    have hpull : pullbackReindexInput N₀ eV eH v' (pullbackScalarInput hcons α' hα' U') =
        pullbackScalarInput hcons₀ α hα (pullbackReindexInput N₀ eV eH w' U') :=
      funext fun h ↦ funext fun i ↦
        reindexApply_cast_of_eq U' (hα_apply h)
          ((order_reindexIncomingEquiv N₀ eV eH v' h).symm.trans (hcons.order_eq (hα' (incV h))))
          ((hcons₀.order_eq (hα h)).trans (order_reindexIncomingEquiv N₀ eV eH w' (α h)).symm) i
    change G₀ (eV.symm w') (pullbackReindexInput N₀ eV eH w' U', lam) =
      G₀ (eV.symm v') (pullbackReindexInput N₀ eV eH v' (pullbackScalarInput hcons α' hα' U'), lam)
    rw [hpull]
    exact isParamScalarSymmetricResponse_iff.mp hG₀_sym hvw α hα
      (pullbackReindexInput N₀ eV eH w' U') lam
  let cle : (IterNode m → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) eV
  have hcle_symm : ∀ (y : Fin n → ℝ) (w : IterNode m), cle.symm y w = y (eV w) := fun _ _ ↦ rfl
  have hcle_apply : ∀ (x : IterNode m → ℝ) (w : IterNode m), cle x (eV w) = x w := fun x w ↦ by
    rw [← hcle_symm (cle x) w, cle.symm_apply_apply]
  have hcle_at : ∀ (x : IterNode m → ℝ) (v' : Fin n), cle x v' = x (eV.symm v') := fun x v' ↦ by
    simpa [eV.apply_symm_apply] using hcle_apply x (eV.symm v')
  have hfield_conj : ∀ (y : Fin n → ℝ) (lam : ℝ),
      (reindexHypernetwork N₀ eV eH).paramScalarField G y lam =
        cle (N₀.paramScalarField G₀ (cle.symm y) lam) := by
    intro y lam; ext v'
    rw [hcle_at, paramScalarField_apply, paramScalarField_apply]
    change G₀ (eV.symm v')
        (pullbackReindexInput N₀ eV eH v'
          (fun h' ↦ (reindexHypernetwork N₀ eV eH).scalarEdgeState y h'.1), lam) =
      G₀ (eV.symm v') (fun h ↦ N₀.scalarEdgeState (cle.symm y) h.1, lam)
    rw [pullbackReindexInput_edgeState]; rfl
  have hmax_N : (reindexHypernetwork N₀ eV eH).maxOrder = 2 := by
    rw [← hmax, maxOrder_def, maxOrder_def]
    refine le_antisymm
      (Finset.sup_le fun h' _ ↦ Finset.le_sup (f := N₀.order) (Finset.mem_univ (eH.symm h')))
      (Finset.sup_le fun h _ ↦ ?_)
    have hle := Finset.le_sup (f := (reindexHypernetwork N₀ eV eH).order) (Finset.mem_univ (eH h))
    simpa [reindexHypernetwork] using hle
  let z : ℝ → Fin n → ℝ := fun lam ↦ cle (z₀ lam)
  refine ⟨n, e, reindexHypernetwork N₀ eV eH, (iterVRel m).comap eV.symm,
    (iterHRel m).comap eH.symm, hcons, (reindexHypernetwork N₀ eV eH).paramScalarField G,
    eV u₀, eV u₁, z, ((2 * m + 1 : ℕ) : ℝ), hmax_N, ⟨G, hG_sym, hG_sm, rfl⟩,
    fun h ↦ hne₀ (eV.injective h), ?_, cle.contDiff.comp hcd₀, ?_, ?_, ?_, ?_, ?_, hp_gt, ?_⟩
  · change iterVRel m (eV.symm (eV u₀)) (eV.symm (eV u₁)); simpa using hrel₀
  · simp [z, hz0₀]
  · filter_upwards [heq₀] with lam hlam
    rw [hfield_conj, ContinuousLinearEquiv.symm_apply_apply, hlam, map_zero]
  · filter_upwards [hstab₀] with lam hlam
    have hconj : (fun y ↦ cle (N₀.paramScalarField G₀ (cle.symm y) lam)) =
        (fun y ↦ (reindexHypernetwork N₀ eV eH).paramScalarField G y lam) :=
      funext fun y ↦ (hfield_conj y lam).symm
    rw [← hconj]; exact (ODE.isAsympStableEquilibrium_conj_iff cle).mpr hlam
  · simpa [z, hcle_apply] using hp0
  · simpa [z, hcle_apply] using hp1
  · simpa [z, hcle_apply] using hpdiff

end IteratedTower

end Papers.arxiv_2311_17186.Hypernetwork
