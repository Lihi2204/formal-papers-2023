module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2310_19369.RampingDispatch

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combined Network and Ramping Economic Dispatch LP `(6a)–(6h)` and Weak Duality

Formalization of the combined network-and-ramping economic dispatch linear program `(6a)–(6h)` from
Section III-D of David Cardona-Vasquez,
Thomas Klatzer, and Sonja Wogrin, *Enhancing Time Series Aggregation For Power System Optimization
Models: Incorporating Network and Ramping Constraints* (`arXiv:2310.19369v1`), including
block-restricted duality-gap identities, weak LP duality, and complementary slackness.

## Main declarations

- `Papers.arxiv_2310_19369.rmpNwFullObj`, `Papers.arxiv_2310_19369.IsRmpNwFullFeasible`,
  `Papers.arxiv_2310_19369.IsRmpNwFullOptimal`, `Papers.arxiv_2310_19369.rmpNwDualObj`,
  `Papers.arxiv_2310_19369.IsRmpNwDualFeasible`,
  `Papers.arxiv_2310_19369.IsRmpNwDualOptimal`.
- `Papers.arxiv_2310_19369.rmpNwFinset_gap_eq`,
  `Papers.arxiv_2310_19369.rmpNwFullObj_sub_rmpNwDualObj_eq`,
  `Papers.arxiv_2310_19369.rmpNw_weak_duality`,
  `Papers.arxiv_2310_19369.rmpNw_complementary_slackness_iff`,
  `Papers.arxiv_2310_19369.isRmpNwFullOptimal_of_duality_eq`,
  `Papers.arxiv_2310_19369.isRmpNwDualOptimal_of_duality_eq`,
  `Papers.arxiv_2310_19369.isRmpNwFullOptimal_of_complementary_slackness`,
  `Papers.arxiv_2310_19369.isRmpNwDualOptimal_of_complementary_slackness`.

## Source correspondence

- `bare_jrnl.tex`, Section III-D (`\label{ssec:flowLimRamping}`, lines 849–868): formulation
  `(6a)–(6h)` with explicit bus export/import
  limits `fMaxOut`, `fMaxIn` and explicit nonnegativity `0 ≤ nsp`, `0 ≤ f`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

private lemma sum2_mul_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] {f g : α → β → ℝ}
    (hf : ∀ a b, 0 ≤ f a b) (hg : ∀ a b, 0 ≤ g a b) :
    (∑ a, ∑ b, f a b * g a b = 0) ↔ ∀ a b, f a b * g a b = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (hf a b) (hg a b)]
  exact forall_congr' fun a ↦ by
    simpa only [Finset.mem_univ, forall_true_left] using Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset β)) fun b _ ↦ mul_nonneg (hf a b) (hg a b)

private lemma sum3_mul_eq_zero_iff {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {f g : α → β → γ → ℝ} (hf : ∀ a b c, 0 ≤ f a b c) (hg : ∀ a b c, 0 ≤ g a b c) :
    (∑ a, ∑ b, ∑ c, f a b c * g a b c = 0) ↔ ∀ a b c, f a b c * g a b c = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg (hf a b c) (hg a b c)]
  exact forall_congr' fun a ↦
    by simpa only [Finset.mem_univ, forall_true_left] using sum2_mul_eq_zero_iff (hf a) (hg a)

private lemma add10_eq_zero_iff {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (h6 : 0 ≤ a6) (h7 : 0 ≤ a7) (h8 : 0 ≤ a8)
    (h9 : 0 ≤ a9) (h10 : 0 ≤ a10) : a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 = 0 ↔
      a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧
      a6 = 0 ∧ a7 = 0 ∧ a8 = 0 ∧ a9 = 0 ∧ a10 = 0 := by
  rw [add_eq_zero_iff_of_nonneg (by linarith) h10, add_eq_zero_iff_of_nonneg (by linarith) h9,
    add_eq_zero_iff_of_nonneg (by linarith) h8, add_eq_zero_iff_of_nonneg (by linarith) h7,
    add_eq_zero_iff_of_nonneg (by linarith) h6, add_eq_zero_iff_of_nonneg (by linarith) h5,
    add_eq_zero_iff_of_nonneg (by linarith) h4, add_eq_zero_iff_of_nonneg (by linarith) h3,
    add_eq_zero_iff_of_nonneg h1 h2]
  simp only [and_assoc]

/-! ### 1. Combined Network and Ramping ED `(6a)–(6h)` Definitions -/

section RmpNwFormulation

variable {N : ℕ} {Node W Th : Type*} [Fintype Node] [DecidableEq Node] [Fintype W] [Fintype Th]

section RmpNwDefs
variable (busW : W → Node) (busT : Th → Node) (vcW : W → ℝ) (vcT : Th → ℝ) (vcNsp cN : ℝ)
  (pMinW : W → ℝ) (pMaxW : W → Fin (N + 1) → ℝ) (pMinT : Th → ℝ) (pMaxT : Th → Fin (N + 1) → ℝ)
  (D : Fin (N + 1) → Node → ℝ) (ru rd : Th → ℝ) (fMaxOut fMaxIn : Node → ℝ)
  (pW : W → Fin (N + 1) → ℝ) (pT : Th → Fin (N + 1) → ℝ)
  (nsp : Fin (N + 1) → Node → ℝ) (f : Fin (N + 1) → Node → Node → ℝ)
  (mc : Fin (N + 1) → Node → ℝ) (muUp muDn : Th → Fin N → ℝ)
  (nuLoW nuHiW : W → Fin (N + 1) → ℝ) (nuLoT nuHiT : Th → Fin (N + 1) → ℝ)
  (lamOut lamIn : Fin (N + 1) → Node → ℝ)

/-- Primal objective `(6a)` of the combined network and ramping economic dispatch LP `(6)`. -/
def rmpNwFullObj : ℝ :=
  (∑ w, ∑ k, vcW w * pW w k) + (∑ t, ∑ k, vcT t * pT t k) +
    (∑ k, ∑ i, vcNsp * nsp k i) + ∑ k, ∑ i, ∑ j, cN * f k j i

omit [DecidableEq Node] in
lemma rmpNwFullObj_def : rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f = (∑ w, ∑ k, vcW w * pW w k) +
    (∑ t, ∑ k, vcT t * pT t k) + (∑ k, ∑ i, vcNsp * nsp k i) + ∑ k, ∑ i, ∑ j, cN * f k j i := rfl

omit [DecidableEq Node] in
@[simp, grind =] lemma rmpNwFullObj_apply : rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f =
    (∑ w, ∑ k, vcW w * pW w k) + (∑ t, ∑ k, vcT t * pT t k) +
      (∑ k, ∑ i, vcNsp * nsp k i) + ∑ k, ∑ i, ∑ j, cN * f k j i := rfl

/-- Primal feasibility `(6b)–(6h)` of the combined network and ramping economic dispatch `(6)`. -/
def IsRmpNwFullFeasible : Prop :=
  (∀ w k, pMinW w ≤ pW w k ∧ pW w k ≤ pMaxW w k) ∧ (∀ t k, pMinT t ≤ pT t k ∧ pT t k ≤ pMaxT t k) ∧
  (∀ k i, (∑ j, f k j i) - (∑ j, f k i j) + nsp k i +
    (∑ w with busW w = i, pW w k) + (∑ t with busT t = i, pT t k) = D k i) ∧
  (∀ t (j : Fin N), pT t j.succ - pT t j.castSucc ≤ ru t) ∧
  (∀ t (j : Fin N), pT t j.castSucc - pT t j.succ ≤ rd t) ∧
  (∀ k i, ∑ j, f k i j ≤ fMaxOut i) ∧ (∀ k i, ∑ j, f k j i ≤ fMaxIn i) ∧
  (∀ k i, 0 ≤ nsp k i) ∧ (∀ k i j, 0 ≤ f k i j)

@[simp, grind =] lemma isRmpNwFullFeasible_iff : IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT
    pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f ↔ (∀ w k, pMinW w ≤ pW w k ∧ pW w k ≤ pMaxW w k) ∧
    (∀ t k, pMinT t ≤ pT t k ∧ pT t k ≤ pMaxT t k) ∧
    (∀ k i, (∑ j, f k j i) - (∑ j, f k i j) + nsp k i +
      (∑ w with busW w = i, pW w k) + (∑ t with busT t = i, pT t k) = D k i) ∧
    (∀ t (j : Fin N), pT t j.succ - pT t j.castSucc ≤ ru t) ∧
    (∀ t (j : Fin N), pT t j.castSucc - pT t j.succ ≤ rd t) ∧
    (∀ k i, ∑ j, f k i j ≤ fMaxOut i) ∧ (∀ k i, ∑ j, f k j i ≤ fMaxIn i) ∧
    (∀ k i, 0 ≤ nsp k i) ∧ (∀ k i j, 0 ≤ f k i j) := .rfl

/-- Primal optimality for the combined network and ramping economic dispatch LP `(6)`. -/
def IsRmpNwFullOptimal : Prop :=
  IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f ∧
    ∀ pW' pT' nsp' f',
      IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW' pT' nsp' f' →
        rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f ≤ rmpNwFullObj vcW vcT vcNsp cN pW' pT' nsp' f'

@[simp, grind =] lemma isRmpNwFullOptimal_iff : IsRmpNwFullOptimal busW busT vcW vcT vcNsp cN pMinW
    pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f ↔
    IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f ∧
      ∀ pW' pT' nsp' f', IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd
          fMaxOut fMaxIn pW' pT' nsp' f' → rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f ≤
          rmpNwFullObj vcW vcT vcNsp cN pW' pT' nsp' f' := .rfl

/-- Dual objective of the combined network and ramping economic dispatch LP `(6)`. -/
def rmpNwDualObj : ℝ :=
  (∑ k, ∑ i, mc k i * D k i) - (∑ t, ∑ j, muUp t j * ru t) - (∑ t, ∑ j, muDn t j * rd t) +
    (∑ w, ∑ k, nuLoW w k * pMinW w) - (∑ w, ∑ k, nuHiW w k * pMaxW w k) +
    (∑ t, ∑ k, nuLoT t k * pMinT t) - (∑ t, ∑ k, nuHiT t k * pMaxT t k) -
    (∑ k, ∑ i, lamOut k i * fMaxOut i) - (∑ k, ∑ i, lamIn k i * fMaxIn i)

omit [DecidableEq Node] in
lemma rmpNwDualObj_def : rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn mc muUp muDn
    nuLoW nuHiW nuLoT nuHiT lamOut lamIn = (∑ k, ∑ i, mc k i * D k i) -
      (∑ t, ∑ j, muUp t j * ru t) - (∑ t, ∑ j, muDn t j * rd t) +
      (∑ w, ∑ k, nuLoW w k * pMinW w) - (∑ w, ∑ k, nuHiW w k * pMaxW w k) +
      (∑ t, ∑ k, nuLoT t k * pMinT t) - (∑ t, ∑ k, nuHiT t k * pMaxT t k) -
      (∑ k, ∑ i, lamOut k i * fMaxOut i) - (∑ k, ∑ i, lamIn k i * fMaxIn i) := rfl

omit [DecidableEq Node] in
@[simp, grind =] lemma rmpNwDualObj_apply : rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd fMaxOut
    fMaxIn mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn = (∑ k, ∑ i, mc k i * D k i) -
      (∑ t, ∑ j, muUp t j * ru t) - (∑ t, ∑ j, muDn t j * rd t) +
      (∑ w, ∑ k, nuLoW w k * pMinW w) - (∑ w, ∑ k, nuHiW w k * pMaxW w k) +
      (∑ t, ∑ k, nuLoT t k * pMinT t) - (∑ t, ∑ k, nuHiT t k * pMaxT t k) -
      (∑ k, ∑ i, lamOut k i * fMaxOut i) - (∑ k, ∑ i, lamIn k i * fMaxIn i) := rfl

/-- Dual feasibility for the combined network and ramping economic dispatch LP `(6)`. -/
def IsRmpNwDualFeasible : Prop :=
  (∀ k i, mc k i ≤ vcNsp) ∧ (∀ k i j, mc k j - mc k i ≤ cN + lamOut k i + lamIn k j) ∧
  (∀ w k, mc k (busW w) = vcW w - nuLoW w k + nuHiW w k) ∧
  (∀ t k, mc k (busT t) = vcT t + (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) -
    (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) - nuLoT t k + nuHiT t k) ∧
  (∀ t j, 0 ≤ muUp t j) ∧ (∀ t j, 0 ≤ muDn t j) ∧ (∀ w k, 0 ≤ nuLoW w k) ∧
  (∀ w k, 0 ≤ nuHiW w k) ∧ (∀ t k, 0 ≤ nuLoT t k) ∧ (∀ t k, 0 ≤ nuHiT t k) ∧
  (∀ k i, 0 ≤ lamOut k i) ∧ (∀ k i, 0 ≤ lamIn k i)

omit [Fintype Node] [DecidableEq Node] [Fintype W] [Fintype Th] in
@[simp, grind =] lemma isRmpNwDualFeasible_iff : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN
    mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn ↔ (∀ k i, mc k i ≤ vcNsp) ∧
    (∀ k i j, mc k j - mc k i ≤ cN + lamOut k i + lamIn k j) ∧
    (∀ w k, mc k (busW w) = vcW w - nuLoW w k + nuHiW w k) ∧
    (∀ t k, mc k (busT t) = vcT t + (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) -
      (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) - nuLoT t k + nuHiT t k) ∧
    (∀ t j, 0 ≤ muUp t j) ∧ (∀ t j, 0 ≤ muDn t j) ∧ (∀ w k, 0 ≤ nuLoW w k) ∧
    (∀ w k, 0 ≤ nuHiW w k) ∧ (∀ t k, 0 ≤ nuLoT t k) ∧ (∀ t k, 0 ≤ nuHiT t k) ∧
    (∀ k i, 0 ≤ lamOut k i) ∧ (∀ k i, 0 ≤ lamIn k i) := .rfl

/-- Dual optimality for the combined network and ramping economic dispatch LP `(6)`. -/
def IsRmpNwDualOptimal : Prop :=
  IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc muUp muDn nuLoW nuHiW nuLoT nuHiT
      lamOut lamIn ∧
    ∀ mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT' lamOut' lamIn',
      IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc' muUp' muDn'
          nuLoW' nuHiW' nuLoT' nuHiT' lamOut' lamIn' →
        rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
          mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT' lamOut' lamIn' ≤
        rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
          mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn

omit [DecidableEq Node] in
@[simp, grind =] lemma isRmpNwDualOptimal_iff : IsRmpNwDualOptimal busW busT vcW vcT vcNsp cN pMinW
    pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn ↔
    IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc muUp muDn nuLoW nuHiW nuLoT nuHiT
        lamOut lamIn ∧
      ∀ mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT' lamOut' lamIn',
        IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc' muUp' muDn' nuLoW' nuHiW' nuLoT' nuHiT'
            lamOut' lamIn' → rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn mc' muUp'
            muDn' nuLoW' nuHiW' nuLoT' nuHiT' lamOut' lamIn' ≤ rmpNwDualObj pMinW pMaxW pMinT pMaxT
            D ru rd fMaxOut fMaxIn mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn := .rfl

end RmpNwDefs

/-! ### 2. Block-Restricted Gap Identity, Weak Duality, and Complementary Slackness -/

section RmpNwDuality

variable {busW : W → Node} {busT : Th → Node} {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp cN : ℝ}
  {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ} {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ}
  {D : Fin (N + 1) → Node → ℝ} {ru rd : Th → ℝ} {fMaxOut fMaxIn : Node → ℝ}
  {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ}
  {nsp : Fin (N + 1) → Node → ℝ} {f : Fin (N + 1) → Node → Node → ℝ}
  {mc : Fin (N + 1) → Node → ℝ} {muUp muDn : Th → Fin N → ℝ}
  {nuLoW nuHiW : W → Fin (N + 1) → ℝ} {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
  {lamOut lamIn : Fin (N + 1) → Node → ℝ}

private lemma sum_mul_filter_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (a : β → ℝ) (bus : α → β) (p : α → ℝ) :
    ∑ i, a i * ∑ g with bus g = i, p g = ∑ g, a (bus g) * p g := by
  rw [(Finset.sum_fiberwise Finset.univ bus (fun g ↦ a (bus g) * p g)).symm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]

/-- Exact block-restricted duality-gap identity for the combined network and ramping ED LP `(6)` on
`s : Finset (Fin (N + 1))` when boundary ramping duals across `s` vanish. -/
theorem rmpNwFinset_gap_eq (s : Finset (Fin (N + 1)))
    (hbal : ∀ k ∈ s, ∀ i, (∑ j, f k j i) - (∑ j, f k i j) + nsp k i +
      (∑ w with busW w = i, pW w k) + (∑ t with busT t = i, pT t k) = D k i)
    (hstatW : ∀ w k, mc k (busW w) = vcW w - nuLoW w k + nuHiW w k)
    (hstatT : ∀ t k, mc k (busT t) = vcT t + (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) -
      (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) - nuLoT t k + nuHiT t k)
    (hbnd : ∀ t (j : Fin N), (j.castSucc ∈ s ↔ j.succ ∈ s) ∨ (muUp t j = 0 ∧ muDn t j = 0)) :
    ((∑ w, ∑ k ∈ s, vcW w * pW w k) + (∑ t, ∑ k ∈ s, vcT t * pT t k) +
        (∑ k ∈ s, ∑ i, vcNsp * nsp k i) + ∑ k ∈ s, ∑ i, ∑ j, cN * f k j i) -
      ((∑ k ∈ s, ∑ i, mc k i * D k i) -
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muUp t j * ru t) -
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muDn t j * rd t) +
        (∑ w, ∑ k ∈ s, nuLoW w k * pMinW w) - (∑ w, ∑ k ∈ s, nuHiW w k * pMaxW w k) +
        (∑ t, ∑ k ∈ s, nuLoT t k * pMinT t) - (∑ t, ∑ k ∈ s, nuHiT t k * pMaxT t k) -
        (∑ k ∈ s, ∑ i, lamOut k i * fMaxOut i) - (∑ k ∈ s, ∑ i, lamIn k i * fMaxIn i)) =
      (∑ k ∈ s, ∑ i, (vcNsp - mc k i) * nsp k i) +
      (∑ k ∈ s, ∑ i, ∑ j, (cN + lamOut k i + lamIn k j - (mc k j - mc k i)) * f k i j) +
      (∑ w, ∑ k ∈ s, nuLoW w k * (pW w k - pMinW w)) +
      (∑ w, ∑ k ∈ s, nuHiW w k * (pMaxW w k - pW w k)) +
      (∑ t, ∑ k ∈ s, nuLoT t k * (pT t k - pMinT t)) +
      (∑ t, ∑ k ∈ s, nuHiT t k * (pMaxT t k - pT t k)) +
      (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
        muUp t j * (ru t - (pT t j.succ - pT t j.castSucc))) +
      (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
        muDn t j * (rd t - (pT t j.castSucc - pT t j.succ))) +
      (∑ k ∈ s, ∑ i, lamOut k i * (fMaxOut i - ∑ j, f k i j)) +
      (∑ k ∈ s, ∑ i, lamIn k i * (fMaxIn i - ∑ j, f k j i)) := by
  have hFlow (k) : ∑ i, mc k i * ((∑ j, f k j i) - (∑ j, f k i j)) =
      ∑ i, ∑ j, (mc k j - mc k i) * f k i j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j ↦ mc k i * f k j i)]; simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hDsum : ∑ k ∈ s, ∑ i, mc k i * D k i =
      (∑ k ∈ s, ∑ i, ∑ j, (mc k j - mc k i) * f k i j) + (∑ k ∈ s, ∑ i, mc k i * nsp k i) +
      (∑ w, ∑ k ∈ s, mc k (busW w) * pW w k) + (∑ t, ∑ k ∈ s, mc k (busT t) * pT t k) := by
    have hstep (k) (hk : k ∈ s) : ∑ i, mc k i * D k i =
        (∑ i, ∑ j, (mc k j - mc k i) * f k i j) + (∑ i, mc k i * nsp k i) +
        (∑ w, mc k (busW w) * pW w k) + (∑ t, mc k (busT t) * pT t k) :=
      calc ∑ i, mc k i * D k i = ∑ i, mc k i * ((∑ j, f k j i) - (∑ j, f k i j) + nsp k i +
            (∑ w with busW w = i, pW w k) + (∑ t with busT t = i, pT t k)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hbal k hk i]
        _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, hFlow k,
            sum_mul_filter_eq (mc k) busW (fun w ↦ pW w k),
            sum_mul_filter_eq (mc k) busT (fun t ↦ pT t k)]
    rw [Finset.sum_congr rfl hstep]; simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k w ↦ mc k (busW w) * pW w k),
      Finset.sum_comm (f := fun k t ↦ mc k (busT t) * pT t k)]
  have hW : ∑ w, ∑ k ∈ s, (vcW w - mc k (busW w)) * pW w k =
      (∑ w, ∑ k ∈ s, nuLoW w k * pW w k) - ∑ w, ∑ k ∈ s, nuHiW w k * pW w k := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hstatW w k]; ring
  have hU : ∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
        muUp t j * (pT t j.succ - pT t j.castSucc) =
      ∑ t, ∑ k ∈ s, (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) * pT t k :=
    Finset.sum_congr rfl fun t _ ↦
      (sum_finset_rmpDualDiff_eq s (muUp t) (pT t) fun j ↦ (hbnd t j).imp id And.left).symm
  have hD : -(∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
        muDn t j * (pT t j.castSucc - pT t j.succ)) =
      ∑ t, ∑ k ∈ s, (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) * pT t k := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_neg_distrib,
      show ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, -(muDn t j * (pT t j.castSucc - pT t j.succ)) =
        ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muDn t j * (pT t j.succ - pT t j.castSucc) from
        Finset.sum_congr rfl fun j _ ↦ by ring]
    exact (sum_finset_rmpDualDiff_eq s (muDn t) (pT t)
      fun j ↦ (hbnd t j).imp id And.right).symm
  have hT : ∑ t, ∑ k ∈ s, (vcT t - mc k (busT t)) * pT t k =
      -(∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muUp t j * (pT t j.succ - pT t j.castSucc)) -
      (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muDn t j * (pT t j.castSucc - pT t j.succ)) +
      (∑ t, ∑ k ∈ s, nuLoT t k * pT t k) - (∑ t, ∑ k ∈ s, nuHiT t k * pT t k) := by
    rw [show -(∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muUp t j * (pT t j.succ - pT t j.castSucc)) -
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muDn t j * (pT t j.castSucc - pT t j.succ)) =
        (∑ t, ∑ k ∈ s, (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) * pT t k) -
        ∑ t, ∑ k ∈ s, (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) * pT t k from by linarith]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hstatT t k]; ring
  have hLamOut : ∑ k ∈ s, ∑ i, lamOut k i * ∑ j, f k i j =
      ∑ k ∈ s, ∑ i, ∑ j, lamOut k i * f k i j :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hLamIn : ∑ k ∈ s, ∑ i, lamIn k i * ∑ j, f k j i =
      ∑ k ∈ s, ∑ i, ∑ j, lamIn k j * f k i j :=
    Finset.sum_congr rfl fun k _ ↦ by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hDsum,
    show ∑ k ∈ s, ∑ i, ∑ j, cN * f k j i = ∑ k ∈ s, ∑ i, ∑ j, cN * f k i j from
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm,
    show ((∑ w, ∑ k ∈ s, vcW w * pW w k) + (∑ t, ∑ k ∈ s, vcT t * pT t k) +
        (∑ k ∈ s, ∑ i, vcNsp * nsp k i) + ∑ k ∈ s, ∑ i, ∑ j, cN * f k i j) -
      (((∑ k ∈ s, ∑ i, ∑ j, (mc k j - mc k i) * f k i j) + (∑ k ∈ s, ∑ i, mc k i * nsp k i) +
        (∑ w, ∑ k ∈ s, mc k (busW w) * pW w k) + (∑ t, ∑ k ∈ s, mc k (busT t) * pT t k)) -
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muUp t j * ru t) -
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muDn t j * rd t) +
        (∑ w, ∑ k ∈ s, nuLoW w k * pMinW w) - (∑ w, ∑ k ∈ s, nuHiW w k * pMaxW w k) +
        (∑ t, ∑ k ∈ s, nuLoT t k * pMinT t) - (∑ t, ∑ k ∈ s, nuHiT t k * pMaxT t k) -
        (∑ k ∈ s, ∑ i, lamOut k i * fMaxOut i) - (∑ k ∈ s, ∑ i, lamIn k i * fMaxIn i)) =
      (∑ k ∈ s, ∑ i, (vcNsp - mc k i) * nsp k i) +
      (∑ k ∈ s, ∑ i, ∑ j, (cN - (mc k j - mc k i)) * f k i j) +
      (∑ w, ∑ k ∈ s, (vcW w - mc k (busW w)) * pW w k) +
      (∑ t, ∑ k ∈ s, (vcT t - mc k (busT t)) * pT t k) +
      (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muUp t j * ru t) +
      (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s, muDn t j * rd t) -
      (∑ w, ∑ k ∈ s, nuLoW w k * pMinW w) + (∑ w, ∑ k ∈ s, nuHiW w k * pMaxW w k) -
      (∑ t, ∑ k ∈ s, nuLoT t k * pMinT t) + (∑ t, ∑ k ∈ s, nuHiT t k * pMaxT t k) +
      (∑ k ∈ s, ∑ i, lamOut k i * fMaxOut i) + (∑ k ∈ s, ∑ i, lamIn k i * fMaxIn i) from by
    simp only [sub_mul, Finset.sum_sub_distrib]; abel, hW, hT,
    show (∑ k ∈ s, ∑ i, ∑ j, (cN - (mc k j - mc k i)) * f k i j) =
      (∑ k ∈ s, ∑ i, ∑ j, (cN + lamOut k i + lamIn k j - (mc k j - mc k i)) * f k i j) -
      (∑ k ∈ s, ∑ i, ∑ j, lamOut k i * f k i j) - ∑ k ∈ s, ∑ i, ∑ j, lamIn k j * f k i j from by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring, ← hLamOut, ← hLamIn]
  simp only [mul_sub, Finset.sum_sub_distrib]; abel

/-- Exact duality-gap identity for the combined network and ramping economic dispatch LP `(6)`. -/
theorem rmpNwFullObj_sub_rmpNwDualObj_eq
    (hbal : ∀ k i, (∑ j, f k j i) - (∑ j, f k i j) + nsp k i +
      (∑ w with busW w = i, pW w k) + (∑ t with busT t = i, pT t k) = D k i)
    (hstatW : ∀ w k, mc k (busW w) = vcW w - nuLoW w k + nuHiW w k)
    (hstatT : ∀ t k, mc k (busT t) = vcT t + (rmpInDual (muUp t) k - rmpOutDual (muUp t) k) -
      (rmpInDual (muDn t) k - rmpOutDual (muDn t) k) - nuLoT t k + nuHiT t k) :
    rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f -
      rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
        mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn =
      (∑ k, ∑ i, (vcNsp - mc k i) * nsp k i) +
      (∑ k, ∑ i, ∑ j, (cN + lamOut k i + lamIn k j - (mc k j - mc k i)) * f k i j) +
      (∑ w, ∑ k, nuLoW w k * (pW w k - pMinW w)) + (∑ w, ∑ k, nuHiW w k * (pMaxW w k - pW w k)) +
      (∑ t, ∑ k, nuLoT t k * (pT t k - pMinT t)) + (∑ t, ∑ k, nuHiT t k * (pMaxT t k - pT t k)) +
      (∑ t, ∑ j : Fin N, muUp t j * (ru t - (pT t j.succ - pT t j.castSucc))) +
      (∑ t, ∑ j : Fin N, muDn t j * (rd t - (pT t j.castSucc - pT t j.succ))) +
      (∑ k, ∑ i, lamOut k i * (fMaxOut i - ∑ j, f k i j)) +
      (∑ k, ∑ i, lamIn k i * (fMaxIn i - ∑ j, f k j i)) := by
  simpa [rmpNwFullObj_apply, rmpNwDualObj_apply] using rmpNwFinset_gap_eq Finset.univ
    (fun k _ i ↦ hbal k i) hstatW hstatT (fun _ _ ↦ Or.inl (by simp))

private lemma rmpNwGap_nonneg_terms
    (hp : IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f)
    (hd : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc muUp muDn nuLoW nuHiW nuLoT nuHiT
      lamOut lamIn) :
    (0 ≤ ∑ k, ∑ i, (vcNsp - mc k i) * nsp k i) ∧
    (0 ≤ ∑ k, ∑ i, ∑ j, (cN + lamOut k i + lamIn k j - (mc k j - mc k i)) * f k i j) ∧
    (0 ≤ ∑ w, ∑ k, nuLoW w k * (pW w k - pMinW w)) ∧
    (0 ≤ ∑ w, ∑ k, nuHiW w k * (pMaxW w k - pW w k)) ∧
    (0 ≤ ∑ t, ∑ k, nuLoT t k * (pT t k - pMinT t)) ∧
    (0 ≤ ∑ t, ∑ k, nuHiT t k * (pMaxT t k - pT t k)) ∧
    (0 ≤ ∑ t, ∑ j : Fin N, muUp t j * (ru t - (pT t j.succ - pT t j.castSucc))) ∧
    (0 ≤ ∑ t, ∑ j : Fin N, muDn t j * (rd t - (pT t j.castSucc - pT t j.succ))) ∧
    (0 ≤ ∑ k, ∑ i, lamOut k i * (fMaxOut i - ∑ j, f k i j)) ∧
    (0 ≤ ∑ k, ∑ i, lamIn k i * (fMaxIn i - ∑ j, f k j i)) :=
  ⟨Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hd.1 k i)) (hp.2.2.2.2.2.2.2.1 k i),
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hd.2.1 k i j)) (hp.2.2.2.2.2.2.2.2 k i j),
    Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hd.2.2.2.2.2.2.1 w k) (sub_nonneg.mpr (hp.1 w k).1),
    Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hd.2.2.2.2.2.2.2.1 w k) (sub_nonneg.mpr (hp.1 w k).2),
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hd.2.2.2.2.2.2.2.2.1 t k) (sub_nonneg.mpr (hp.2.1 t k).1),
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hd.2.2.2.2.2.2.2.2.2.1 t k) (sub_nonneg.mpr (hp.2.1 t k).2),
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hd.2.2.2.2.1 t j) (sub_nonneg.mpr (hp.2.2.2.1 t j)),
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hd.2.2.2.2.2.1 t j) (sub_nonneg.mpr (hp.2.2.2.2.1 t j)),
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hd.2.2.2.2.2.2.2.2.2.2.1 k i) (sub_nonneg.mpr (hp.2.2.2.2.2.1 k i)),
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hd.2.2.2.2.2.2.2.2.2.2.2 k i) (sub_nonneg.mpr (hp.2.2.2.2.2.2.1 k i))⟩

/-- **Weak LP duality** for the combined network and ramping economic dispatch LP `(6)`. -/
theorem rmpNw_weak_duality
    (hp : IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f)
    (hd : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc muUp muDn nuLoW nuHiW nuLoT nuHiT
      lamOut lamIn) : rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn mc muUp muDn
      nuLoW nuHiW nuLoT nuHiT lamOut lamIn ≤ rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f := by
  have h := rmpNwGap_nonneg_terms hp hd
  rw [← sub_nonneg, rmpNwFullObj_sub_rmpNwDualObj_eq hp.2.2.1 hd.2.2.1 hd.2.2.2.1]; linarith

/-- **Complementary slackness** characterization of zero duality gap for `(6)`. -/
theorem rmpNw_complementary_slackness_iff
    (hp : IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f)
    (hd : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc muUp muDn nuLoW nuHiW nuLoT nuHiT
      lamOut lamIn) :
    rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f = rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd
      fMaxOut fMaxIn mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn ↔
      (∀ k i, (vcNsp - mc k i) * nsp k i = 0) ∧
      (∀ k i j, (cN + lamOut k i + lamIn k j - (mc k j - mc k i)) * f k i j = 0) ∧
      (∀ w k, nuLoW w k * (pW w k - pMinW w) = 0) ∧
      (∀ w k, nuHiW w k * (pMaxW w k - pW w k) = 0) ∧
      (∀ t k, nuLoT t k * (pT t k - pMinT t) = 0) ∧
      (∀ t k, nuHiT t k * (pMaxT t k - pT t k) = 0) ∧
      (∀ t (j : Fin N), muUp t j * (ru t - (pT t j.succ - pT t j.castSucc)) = 0) ∧
      (∀ t (j : Fin N), muDn t j * (rd t - (pT t j.castSucc - pT t j.succ)) = 0) ∧
      (∀ k i, lamOut k i * (fMaxOut i - ∑ j, f k i j) = 0) ∧
      (∀ k i, lamIn k i * (fMaxIn i - ∑ j, f k j i) = 0) := by
  have h := rmpNwGap_nonneg_terms hp hd
  rw [← sub_eq_zero, rmpNwFullObj_sub_rmpNwDualObj_eq hp.2.2.1 hd.2.2.1 hd.2.2.2.1,
    add10_eq_zero_iff h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2,
    sum2_mul_eq_zero_iff (fun k i ↦ sub_nonneg.mpr (hd.1 k i)) hp.2.2.2.2.2.2.2.1,
    sum3_mul_eq_zero_iff (fun k i j ↦ sub_nonneg.mpr (hd.2.1 k i j)) hp.2.2.2.2.2.2.2.2,
    sum2_mul_eq_zero_iff hd.2.2.2.2.2.2.1 fun w k ↦ sub_nonneg.mpr (hp.1 w k).1,
    sum2_mul_eq_zero_iff hd.2.2.2.2.2.2.2.1 fun w k ↦ sub_nonneg.mpr (hp.1 w k).2,
    sum2_mul_eq_zero_iff hd.2.2.2.2.2.2.2.2.1 fun t k ↦ sub_nonneg.mpr (hp.2.1 t k).1,
    sum2_mul_eq_zero_iff hd.2.2.2.2.2.2.2.2.2.1 fun t k ↦ sub_nonneg.mpr (hp.2.1 t k).2,
    sum2_mul_eq_zero_iff hd.2.2.2.2.1 fun t j ↦ sub_nonneg.mpr (hp.2.2.2.1 t j),
    sum2_mul_eq_zero_iff hd.2.2.2.2.2.1 fun t j ↦ sub_nonneg.mpr (hp.2.2.2.2.1 t j),
    sum2_mul_eq_zero_iff hd.2.2.2.2.2.2.2.2.2.2.1 fun k i ↦ sub_nonneg.mpr (hp.2.2.2.2.2.1 k i),
    sum2_mul_eq_zero_iff hd.2.2.2.2.2.2.2.2.2.2.2 fun k i ↦
      sub_nonneg.mpr (hp.2.2.2.2.2.2.1 k i)]

/-- Zero duality gap certifies primal optimality for `(6)`. -/
theorem isRmpNwFullOptimal_of_duality_eq
    (hp : IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f)
    (hd : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc muUp muDn nuLoW nuHiW nuLoT nuHiT
      lamOut lamIn)
    (heq : rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f = rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd
      fMaxOut fMaxIn mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn) :
    IsRmpNwFullOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
      pW pT nsp f :=
  ⟨hp, fun _ _ _ _ hp' ↦ heq.trans_le (rmpNw_weak_duality hp' hd)⟩

/-- Zero duality gap certifies dual optimality for `(6)`. -/
theorem isRmpNwDualOptimal_of_duality_eq
    (hp : IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f)
    (hd : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc muUp muDn nuLoW nuHiW nuLoT nuHiT
      lamOut lamIn)
    (heq : rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f = rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd
      fMaxOut fMaxIn mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn) :
    IsRmpNwDualOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
      mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn :=
  ⟨hd, fun _ _ _ _ _ _ _ _ _ hd' ↦ (rmpNw_weak_duality hp hd').trans_eq heq⟩

/-- Complementary slackness certifies primal optimality for `(6)`. -/
theorem isRmpNwFullOptimal_of_complementary_slackness
    (hp : IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f)
    (hd : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc muUp muDn nuLoW nuHiW nuLoT nuHiT
      lamOut lamIn) (hcs : (∀ k i, (vcNsp - mc k i) * nsp k i = 0) ∧
      (∀ k i j, (cN + lamOut k i + lamIn k j - (mc k j - mc k i)) * f k i j = 0) ∧
      (∀ w k, nuLoW w k * (pW w k - pMinW w) = 0) ∧
      (∀ w k, nuHiW w k * (pMaxW w k - pW w k) = 0) ∧
      (∀ t k, nuLoT t k * (pT t k - pMinT t) = 0) ∧
      (∀ t k, nuHiT t k * (pMaxT t k - pT t k) = 0) ∧
      (∀ t (j : Fin N), muUp t j * (ru t - (pT t j.succ - pT t j.castSucc)) = 0) ∧
      (∀ t (j : Fin N), muDn t j * (rd t - (pT t j.castSucc - pT t j.succ)) = 0) ∧
      (∀ k i, lamOut k i * (fMaxOut i - ∑ j, f k i j) = 0) ∧
      (∀ k i, lamIn k i * (fMaxIn i - ∑ j, f k j i) = 0)) :
    IsRmpNwFullOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
      pW pT nsp f :=
  isRmpNwFullOptimal_of_duality_eq hp hd ((rmpNw_complementary_slackness_iff hp hd).mpr hcs)

/-- Complementary slackness certifies dual optimality for `(6)`. -/
theorem isRmpNwDualOptimal_of_complementary_slackness
    (hp : IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f)
    (hd : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc muUp muDn nuLoW nuHiW nuLoT nuHiT
      lamOut lamIn) (hcs : (∀ k i, (vcNsp - mc k i) * nsp k i = 0) ∧
      (∀ k i j, (cN + lamOut k i + lamIn k j - (mc k j - mc k i)) * f k i j = 0) ∧
      (∀ w k, nuLoW w k * (pW w k - pMinW w) = 0) ∧
      (∀ w k, nuHiW w k * (pMaxW w k - pW w k) = 0) ∧
      (∀ t k, nuLoT t k * (pT t k - pMinT t) = 0) ∧
      (∀ t k, nuHiT t k * (pMaxT t k - pT t k) = 0) ∧
      (∀ t (j : Fin N), muUp t j * (ru t - (pT t j.succ - pT t j.castSucc)) = 0) ∧
      (∀ t (j : Fin N), muDn t j * (rd t - (pT t j.castSucc - pT t j.succ)) = 0) ∧
      (∀ k i, lamOut k i * (fMaxOut i - ∑ j, f k i j) = 0) ∧
      (∀ k i, lamIn k i * (fMaxIn i - ∑ j, f k j i) = 0)) :
    IsRmpNwDualOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
      mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn :=
  isRmpNwDualOptimal_of_duality_eq hp hd ((rmpNw_complementary_slackness_iff hp hd).mpr hcs)

end RmpNwDuality

end RmpNwFormulation

end Papers.arxiv_2310_19369
