module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v1),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05355.CountableBanach
public import Papers.arxiv_2303_05355.OmniscienceRealizers

import PaperLib.Logic.ReverseMathematics.BaireContinuity
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Banach's Theorem on $\mathbb{N}$ in Higher-Order Reverse Mathematics

This module formalizes the Skolemized higher-order Banach principles on $\mathbb{N}$ and their
equivalence with Kleene's $(\exists^2)$ over Kohlenbach's base system $\mathsf{RCA}_0^\omega$,
following Section 5 of Jeffry L. Hirst and Carl Mummert, *Banach's theorem in higher order
reverse mathematics* (`main.tex`, `arXiv:2303.05355v1`), proved
under standard Lean axioms:

1. **Bounded Banach functional on $\mathbb{N}$**: `IsBoundedBanachNatFunctional`,
   `ModelsBoundedBanachNat` ($(\mathsf{bB}_{\mathbb{N}})$), and
   `modelsBoundedBanachNat_of_modelsWKL` deriving $(\mathsf{bB}_{\mathbb{N}})$ from uniform
   Weak König's Lemma $(\mathsf{WKL})$ via a single tree functional implementing back-and-forth
   clauses (i)--(iv).
2. **Bounding functional**: `IsBoundingFunctional`, `ModelsBoundingFunctional` ($(\mathsf{b})$),
   and `modelsBoundingFunctional_of_modelsExists2` deriving $(\mathsf{b})$ from $(\exists^2)$ via
   Kohlenbach's $\mu_0$.
3. **Unbounded Banach functional on $\mathbb{N}$**: `IsBanachNatFunctional`, `ModelsBanachNat`
   ($(\mathsf{B}_{\mathbb{N}})$), `ModelsBanachNat.modelsBoundedBanachNat`, and
   `modelsBanachNat_of_modelsExists2`.
4. **Reversal from $(\mathsf{bB}_{\mathbb{N}})$ to $(\mathsf{LLPO})$**:
   `modelsLLPO_of_modelsBoundedBanachNat` via the shifted arrow chains $f_0, f_1$ bounded by
   $b_0(n) = n + 2$ and $b_1(n) = n$, realizing $(\mathsf{LLPOmin})$ at input $1$.
5. **Main collapse equivalence on $\mathbb{N}$**: `modelsExists2_tfae_banachNat` showing the
   pairwise equivalence of $(\exists^2)$, $(\mathsf{B}_{\mathbb{N}})$, and
   $(\mathsf{bB}_{\mathbb{N}})$ over $\mathsf{RCA}_0^\omega$, together with positive and negative
   witnesses on `TypeStructure.full` and `TypeStructure.continuous`.

## Main declarations

- `IsBoundedBanachNatFunctional`, `ModelsBoundedBanachNat`, `modelsBoundedBanachNat_of_modelsWKL`:
  bounded Banach functional principle $(\mathsf{bB}_{\mathbb{N}})$ and its derivation from
  $(\mathsf{WKL})$ over $\mathsf{RCA}_0^\omega$.
- `IsBoundingFunctional`, `ModelsBoundingFunctional`, `modelsBoundingFunctional_of_modelsExists2`:
  bounding functional principle $(\mathsf{b})$ and its derivation from $(\exists^2)$.
- `IsBanachNatFunctional`, `ModelsBanachNat`, `modelsBanachNat_of_modelsExists2`: unbounded Banach
  functional principle $(\mathsf{B}_{\mathbb{N}})$ and its derivation from $(\exists^2)$.
- `modelsLLPO_of_modelsBoundedBanachNat`: reversal from $(\mathsf{bB}_{\mathbb{N}})$ to
  $(\mathsf{LLPO})$ over $\mathsf{RCA}_0^\omega$.
- `modelsExists2_tfae_banachNat`, `modelsExists2_iff_modelsBanachNat`,
  `modelsExists2_iff_modelsBoundedBanachNat`, `modelsBanachNat_iff_modelsBoundedBanachNat`:
  pairwise equivalence of $(\exists^2)$, $(\mathsf{B}_{\mathbb{N}})$, and
  $(\mathsf{bB}_{\mathbb{N}})$ over $\mathsf{RCA}_0^\omega$.

## Source correspondence

- `main.tex` (`arXiv:2303.05355v1`, Section 5):
  - Bounded Banach definition (lines 711–714): `IsBoundedBanachNatFunctional`,
    `ModelsBoundedBanachNat`.
  - `Proposition \ref{WKLbBN}` (lines 716–762): `modelsBoundedBanachNat_of_modelsWKL`.
  - `Definition \ref{BN1}` (lines 768–771): `IsBoundingFunctional`, `ModelsBoundingFunctional`.
  - `Lemma \ref{BN2}` (lines 773–779): `modelsBoundingFunctional_of_modelsExists2`.
  - Unbounded Banach definition (lines 784–789): `IsBanachNatFunctional`, `ModelsBanachNat`.
  - `Proposition \ref{A10}` (lines 791–797): `modelsBanachNat_of_modelsExists2`.
  - `Proposition \ref{B10}` and `Figure \ref{B10fig}` (lines 802–988):
    `modelsLLPO_of_modelsBoundedBanachNat`.
  - `Theorem \ref{BanachN}` (lines 992–1003): `modelsExists2_tfae_banachNat`,
    `modelsExists2_iff_modelsBanachNat`, `modelsExists2_iff_modelsBoundedBanachNat`,
    `modelsBanachNat_iff_modelsBoundedBanachNat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_05355

open scoped SimpleType
open TypeStructure

section RawEvalHelpers

private theorem compile_lam4 {M : TypeStructure} (hC : M.HasCombinators)
    {σ₀ σ₁ σ₂ σ₃ τ : SimpleType} (t : CombTerm M [σ₃, σ₂, σ₁, σ₀] τ)
    (a : M.carrier σ₀) (b : M.carrier σ₁) (c : M.carrier σ₂) (d : M.carrier σ₃) :
    M.app (M.app (M.app (M.app ((((t.lam hC).lam hC).lam hC).lam hC).compile a) b) c) d =
      t.eval (d, c, b, a, PUnit.unit) := by
  rw [CombTerm.compile_lam3, CombTerm.eval_lam]

private theorem compile_lam5 {M : TypeStructure} (hC : M.HasCombinators)
    {σ₀ σ₁ σ₂ σ₃ σ₄ τ : SimpleType} (t : CombTerm M [σ₄, σ₃, σ₂, σ₁, σ₀] τ)
    (a : M.carrier σ₀) (b : M.carrier σ₁) (c : M.carrier σ₂) (d : M.carrier σ₃)
    (e : M.carrier σ₄) :
    M.app (M.app (M.app (M.app (M.app (((((t.lam hC).lam hC).lam hC).lam hC).lam hC).compile
      a) b) c) d) e = t.eval (e, d, c, b, a, PUnit.unit) := by
  rw [compile_lam4, CombTerm.eval_lam]

private theorem ne_zero_iff_eq_one {M₀ : Type*} [ExpArith M₀] {a : M₀} (ha : a ≤ 1) :
    a ≠ 0 ↔ a = 1 :=
  ⟨eq_one_of_le_one_of_ne_zero ha, fun h ↦ h ▸ one_ne_zero⟩

private theorem modM_two_of_le_one {M₀ : Type*} [ExpArith M₀] {r : M₀} (hr : r ≤ 1) :
    ExpArith.modM r 2 = r := by
  have hlt : r < 2 := lt_of_le_of_lt hr (by
    rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)
  exact (ExpArith.divM_eq_and_modM_eq (a := r) (b := 2) (q := 0) (r := r) (by simp) hlt).2

private theorem modM_two_eq_zero_iff_isEvenM {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (n : M₀) :
    ExpArith.modM n 2 = 0 ↔ IsEvenM n := by
  refine ⟨fun h0 ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨q, r, hqr, hr2⟩ := ExpArith.exists_div_mod_of_isigma0 hI0 (a := n) ExpArith.two_pos
    have hr0 : r = 0 := ((ExpArith.divM_eq_and_modM_eq hqr hr2).2.symm.trans h0)
    exact (isEvenM_iff n).mpr ⟨q, by simpa [hr0] using hqr.symm⟩
  · obtain ⟨k, hk⟩ := (isEvenM_iff n).mp he
    exact (ExpArith.divM_eq_and_modM_eq (q := k) (r := 0) (by simpa using hk.symm)
      ExpArith.two_pos).2

private theorem toNat_ite01 {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (c a b : M.carrier .base) :
    M.toNat (M.app (M.app (M.app (M.opIte01 hC hA) c) a) b) =
      if M.toNat c = 0 then M.toNat b else M.toNat a := by
  by_cases hc : M.toNat c = 0
  · conv_lhs => rw [← M.ofNat_toNat c, ← M.ofNat_toNat a, ← M.ofNat_toNat b]
    rw [hc, M.toNat_app_opIte01_zero hC hA]
    split_ifs
    · rfl
    · contradiction
  · conv_lhs => rw [← M.ofNat_toNat c, ← M.ofNat_toNat a, ← M.ofNat_toNat b]
    rw [M.toNat_app_opIte01_of_ne_zero hC hA hc]
    split_ifs
    rfl

private theorem toNat_add_raw {M : TypeStructure} (hA : M.HasArithOps)
    (x y : M.carrier .base) :
    M.toNat (M.app (M.app (M.opAdd hA) x) y) = M.toNat x + M.toNat y := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact M.toNat_app_opAdd hA (M.toNat x) (M.toNat y)

private theorem toNat_sub_raw {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (x y : M.carrier .base) :
    M.toNat (M.app (M.app (M.opSub hC hA) x) y) = ExpArith.subM (M.toNat x) (M.toNat y) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact M.toNat_app_opSub_eq_subM hC hA hQF (M.toNat x) (M.toNat y)

private theorem toNat_exp2_raw {M : TypeStructure} (hA : M.HasArithOps) (x : M.carrier .base) :
    M.toNat (M.app (M.opExp2 hA) x) = ExpArith.exp2 (M.toNat x) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.evalNat1_def]
  exact M.evalNat1_opExp2 hA (M.toNat x)

private theorem toNat_mod2_raw {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (x : M.carrier .base) :
    M.toNat (M.app (M.opMod2 hC hA) x) = ExpArith.modM (M.toNat x) 2 := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.evalNat1_def]
  exact M.evalNat1_opMod2 hC hA hQF (M.toNat x)

private theorem toNat_seqAt_raw {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (hI0 : ModelsISigma 0 M.natCarrier M.omegaModel)
    (k c i : M.carrier .base) :
    M.toNat (M.app (M.app (M.app (M.opSeqAt hC hA) k) c) i) =
      ExpArith.seqAt (M.toNat k) (M.toNat c) (M.toNat i) := by
  conv_lhs => rw [← M.ofNat_toNat k, ← M.ofNat_toNat c, ← M.ofNat_toNat i]
  exact M.toNat_app_opSeqAt hC hA hQF hI0 (M.toNat k) (M.toNat c) (M.toNat i)

private theorem toNat_mPair_raw {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (x y : M.carrier .base) :
    M.toNat (M.app (M.app (M.opMPair hC hA) x) y) = ExpArith.mPair (M.toNat x) (M.toNat y) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact M.toNat_app_opMPair hC hA hQF (M.toNat x) (M.toNat y)

private theorem toNat_mUnpair1_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (hI0 : ModelsISigma 0 M.natCarrier M.omegaModel) (p : M.carrier .base) :
    M.toNat (M.app (M.opMUnpair1 hC hA) p) = ExpArith.mUnpair1 (M.toNat p) := by
  conv_lhs => rw [← M.ofNat_toNat p, ← M.evalNat1_def]
  exact M.evalNat1_opMUnpair1 hC hA hQF hI0 (M.toNat p)

private theorem toNat_mUnpair2_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (hI0 : ModelsISigma 0 M.natCarrier M.omegaModel) (p : M.carrier .base) :
    M.toNat (M.app (M.opMUnpair2 hC hA) p) = ExpArith.mUnpair2 (M.toNat p) := by
  conv_lhs => rw [← M.ofNat_toNat p, ← M.evalNat1_def]
  exact M.evalNat1_opMUnpair2 hC hA hQF hI0 (M.toNat p)

private theorem app_add_raw {M : TypeStructure} (hA : M.HasArithOps)
    (x y : M.carrier .base) :
    M.app (M.app (M.opAdd hA) x) y = M.ofNat (M.toNat x + M.toNat y) :=
  M.toNat_inj.mp (by rw [toNat_add_raw hA, M.toNat_ofNat])

private theorem app_sub_raw {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) (x y : M.carrier .base) :
    M.app (M.app (M.opSub hC hA) x) y = M.ofNat (ExpArith.subM (M.toNat x) (M.toNat y)) :=
  M.toNat_inj.mp (by rw [toNat_sub_raw hC hA hQF, M.toNat_ofNat])

private theorem app_exp2_raw {M : TypeStructure} (hA : M.HasArithOps) (x : M.carrier .base) :
    M.app (M.opExp2 hA) x = M.ofNat (ExpArith.exp2 (M.toNat x)) :=
  M.toNat_inj.mp (by rw [toNat_exp2_raw hA, M.toNat_ofNat])

private theorem app_mUnpair1_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (hI0 : ModelsISigma 0 M.natCarrier M.omegaModel) (p : M.carrier .base) :
    M.app (M.opMUnpair1 hC hA) p = M.ofNat (ExpArith.mUnpair1 (M.toNat p)) :=
  M.toNat_inj.mp (by rw [toNat_mUnpair1_raw hC hA hQF hI0, M.toNat_ofNat])

private theorem app_mUnpair2_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (hI0 : ModelsISigma 0 M.natCarrier M.omegaModel) (p : M.carrier .base) :
    M.app (M.opMUnpair2 hC hA) p = M.ofNat (ExpArith.mUnpair2 (M.toNat p)) :=
  M.toNat_inj.mp (by rw [toNat_mUnpair2_raw hC hA hQF hI0, M.toNat_ofNat])

private theorem toNat_not01_eq_zero_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (x : M.carrier .base) :
    M.toNat (M.app (M.opNot01 hC hA) x) = 0 ↔ M.toNat x ≠ 0 := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.evalNat1_def]
  exact M.evalNat1_opNot01_eq_zero_iff hC hA (M.toNat x)

private theorem toNat_eqInd_eq_zero_raw {M : TypeStructure} (hA : M.HasArithOps)
    (x y : M.carrier .base) :
    M.toNat (M.app (M.app (M.opEqInd hA) x) y) = 0 ↔ M.toNat x ≠ M.toNat y := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact M.eval_opEqInd_eq_zero_iff hA (M.toNat x) (M.toNat y)

private theorem toNat_leInd_eq_zero_raw {M : TypeStructure} (hA : M.HasArithOps)
    (x y : M.carrier .base) :
    M.toNat (M.app (M.app (M.opLeInd hA) x) y) = 0 ↔ M.toNat y < M.toNat x := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact M.eval_opLeInd_eq_zero_iff hA (M.toNat x) (M.toNat y)

private theorem toNat_and01_le_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (x y : M.carrier .base) :
    M.toNat (M.app (M.app (M.opAnd01 hC hA) x) y) ≤ 1 := by
  rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]; exact M.toNat_app_opAnd01_le hC hA _ _

private theorem toNat_and01_eq_one_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (x y : M.carrier .base) :
    M.toNat (M.app (M.app (M.opAnd01 hC hA) x) y) = 1 ↔ M.toNat x ≠ 0 ∧ M.toNat y ≠ 0 := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact M.toNat_app_opAnd01_eq_one_iff hC hA (M.toNat x) (M.toNat y)

private theorem toNat_and01_ne_zero_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (x y : M.carrier .base) :
    M.toNat (M.app (M.app (M.opAnd01 hC hA) x) y) ≠ 0 ↔ M.toNat x ≠ 0 ∧ M.toNat y ≠ 0 :=
  (ne_zero_iff_eq_one (toNat_and01_le_raw hC hA x y)).trans (toNat_and01_eq_one_raw hC hA x y)

private theorem toNat_imp01_le_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (x y : M.carrier .base) :
    M.toNat (M.app (M.app (M.opImp01 hC hA) x) y) ≤ 1 := by
  rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]; exact M.toNat_app_opImp01_le hC hA _ _

private theorem toNat_imp01_eq_one_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (x y : M.carrier .base) :
    M.toNat (M.app (M.app (M.opImp01 hC hA) x) y) = 1 ↔ (M.toNat x ≠ 0 → M.toNat y ≠ 0) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact M.toNat_app_opImp01_eq_one_iff hC hA (M.toNat x) (M.toNat y)

private theorem toNat_imp01_ne_zero_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (x y : M.carrier .base) :
    M.toNat (M.app (M.app (M.opImp01 hC hA) x) y) ≠ 0 ↔ (M.toNat x ≠ 0 → M.toNat y ≠ 0) :=
  (ne_zero_iff_eq_one (toNat_imp01_le_raw hC hA x y)).trans (toNat_imp01_eq_one_raw hC hA x y)

private theorem toNat_bddEx_le_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (P : M.carrier (.base ⇒ .base)) (x : M.carrier .base) :
    M.toNat (M.app (M.app (M.opBddEx hC hA) P) x) ≤ 1 := by
  rw [← M.ofNat_toNat x]; exact M.toNat_app_opBddEx_le hC hA P _

private theorem toNat_bddEx_eq_one_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (P : M.carrier (.base ⇒ .base)) (x : M.carrier .base) :
    M.toNat (M.app (M.app (M.opBddEx hC hA) P) x) = 1 ↔ ∃ t ≤ M.toNat x, M.evalNat1 P t = 0 := by
  conv_lhs => rw [← M.ofNat_toNat x]
  exact M.toNat_app_opBddEx_eq_one_iff hC hA hQF P (M.toNat x)

private theorem toNat_bddEx_ne_zero_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (P : M.carrier (.base ⇒ .base)) (x : M.carrier .base) :
    M.toNat (M.app (M.app (M.opBddEx hC hA) P) x) ≠ 0 ↔ ∃ t ≤ M.toNat x, M.evalNat1 P t = 0 :=
  (ne_zero_iff_eq_one (toNat_bddEx_le_raw hC hA P x)).trans
    (toNat_bddEx_eq_one_raw hC hA hQF P x)

private theorem toNat_bddEx_eq_zero_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (P : M.carrier (.base ⇒ .base)) (x : M.carrier .base) :
    M.toNat (M.app (M.app (M.opBddEx hC hA) P) x) = 0 ↔ ∀ t ≤ M.toNat x, M.evalNat1 P t ≠ 0 := by
  conv_lhs => rw [← M.ofNat_toNat x]
  exact M.toNat_app_opBddEx_eq_zero_iff hC hA hQF P (M.toNat x)

private theorem toNat_bddAll_le_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (P : M.carrier (.base ⇒ .base)) (x : M.carrier .base) :
    M.toNat (M.app (M.app (M.opBddAll hC hA) P) x) ≤ 1 := by
  rw [← M.ofNat_toNat x]; exact M.toNat_app_opBddAll_le hC hA P _

private theorem toNat_bddAll_eq_one_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (P : M.carrier (.base ⇒ .base)) (x : M.carrier .base) :
    M.toNat (M.app (M.app (M.opBddAll hC hA) P) x) = 1 ↔ ∀ t ≤ M.toNat x, M.evalNat1 P t = 0 := by
  conv_lhs => rw [← M.ofNat_toNat x]
  exact M.toNat_app_opBddAll_eq_one_iff hC hA hQF P (M.toNat x)

private theorem toNat_bddAll_ne_zero_raw {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA)
    (P : M.carrier (.base ⇒ .base)) (x : M.carrier .base) :
    M.toNat (M.app (M.app (M.opBddAll hC hA) P) x) ≠ 0 ↔ ∀ t ≤ M.toNat x, M.evalNat1 P t = 0 :=
  (ne_zero_iff_eq_one (toNat_bddAll_le_raw hC hA P x)).trans
    (toNat_bddAll_eq_one_raw hC hA hQF P x)

end RawEvalHelpers

section BoundedBanachNat

/-- Predicate asserting that `bB` is a bounded Banach functional $\mathsf{bB}_{\mathbb{N}}$ on `M`:
for every pair of injections $f_0, f_1$ with range-bounding functions $b_0, b_1$,
$h = \mathsf{bB}_{\mathbb{N}}(f_0, f_1, b_0, b_1)$ is a bijection satisfying
$h(m) = n \to f_0(m) = n \lor f_1(n) = m$. -/
@[expose] def IsBoundedBanachNatFunctional (M : TypeStructure)
    (bB : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  ∀ f₀ f₁ b₀ b₁ : M.carrier (.base ⇒ .base),
    Function.Injective (M.evalNat1 f₀) → Function.Injective (M.evalNat1 f₁) →
    IsRangeBound (M.evalNat1 f₀) (M.evalNat1 b₀) →
    IsRangeBound (M.evalNat1 f₁) (M.evalNat1 b₁) →
    Function.Bijective (M.evalNat1 (M.app (M.app (M.app (M.app bB f₀) f₁) b₀) b₁)) ∧
      ∀ m n : M.natCarrier,
        M.evalNat1 (M.app (M.app (M.app (M.app bB f₀) f₁) b₀) b₁) m = n →
          M.evalNat1 f₀ m = n ∨ M.evalNat1 f₁ n = m

/-- Definitional unfolding of `IsBoundedBanachNatFunctional`. -/
theorem isBoundedBanachNatFunctional_def (M : TypeStructure)
    (bB : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base))) :
    IsBoundedBanachNatFunctional M bB =
      ∀ f₀ f₁ b₀ b₁ : M.carrier (.base ⇒ .base),
        Function.Injective (M.evalNat1 f₀) → Function.Injective (M.evalNat1 f₁) →
        IsRangeBound (M.evalNat1 f₀) (M.evalNat1 b₀) →
        IsRangeBound (M.evalNat1 f₁) (M.evalNat1 b₁) →
        Function.Bijective (M.evalNat1 (M.app (M.app (M.app (M.app bB f₀) f₁) b₀) b₁)) ∧
          ∀ m n : M.natCarrier,
            M.evalNat1 (M.app (M.app (M.app (M.app bB f₀) f₁) b₀) b₁) m = n →
              M.evalNat1 f₀ m = n ∨ M.evalNat1 f₁ n = m := rfl

/-- Equivalence characterization of `IsBoundedBanachNatFunctional`. -/
@[simp, grind =] theorem isBoundedBanachNatFunctional_iff {M : TypeStructure}
    {bB : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    IsBoundedBanachNatFunctional M bB ↔
      ∀ f₀ f₁ b₀ b₁ : M.carrier (.base ⇒ .base),
        Function.Injective (M.evalNat1 f₀) → Function.Injective (M.evalNat1 f₁) →
        IsRangeBound (M.evalNat1 f₀) (M.evalNat1 b₀) →
        IsRangeBound (M.evalNat1 f₁) (M.evalNat1 b₁) →
        Function.Bijective (M.evalNat1 (M.app (M.app (M.app (M.app bB f₀) f₁) b₀) b₁)) ∧
          ∀ m n : M.natCarrier,
            M.evalNat1 (M.app (M.app (M.app (M.app bB f₀) f₁) b₀) b₁) m = n →
              M.evalNat1 f₀ m = n ∨ M.evalNat1 f₁ n = m := Iff.rfl

/-- Skolemized bounded Banach principle $(\mathsf{bB}_{\mathbb{N}})$ on `M`. -/
@[expose] def ModelsBoundedBanachNat (M : TypeStructure) : Prop :=
  ∃ bB : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
    (.base ⇒ .base) ⇒ (.base ⇒ .base)), IsBoundedBanachNatFunctional M bB

/-- Definitional unfolding of `ModelsBoundedBanachNat`. -/
theorem modelsBoundedBanachNat_def (M : TypeStructure) :
    ModelsBoundedBanachNat M =
      ∃ bB : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
        (.base ⇒ .base) ⇒ (.base ⇒ .base)), IsBoundedBanachNatFunctional M bB := rfl

/-- Equivalence characterization of `ModelsBoundedBanachNat`. -/
@[simp, grind =] theorem modelsBoundedBanachNat_iff {M : TypeStructure} :
    ModelsBoundedBanachNat M ↔
      ∃ bB : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
        (.base ⇒ .base) ⇒ (.base ⇒ .base)), IsBoundedBanachNatFunctional M bB := Iff.rfl

/-- Over $\mathsf{RCA}_0^\omega$, uniform Weak König's Lemma $(\mathsf{WKL})$ implies the bounded
Banach principle $(\mathsf{bB}_{\mathbb{N}})$ via a single application of $\mathsf{WKL}$ to the
total tree functional implementing back-and-forth clauses (i)--(iv). -/
theorem modelsBoundedBanachNat_of_modelsWKL {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hWKL : M.ModelsWKL) : ModelsBoundedBanachNat M := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨WKL, hWKL_spec⟩ := hWKL
  let neqVal : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA))
        (.app (.app (.val (M.opEqInd hA)) (.app CombTerm.v2 .here)) CombTerm.v1)).compile
  have hneqVal_zero (f : M.carrier (.base ⇒ .base)) (y t : M.natCarrier) :
      M.evalNat1 (M.app (M.app neqVal f) (M.ofNat y)) t = 0 ↔ M.evalNat1 f t = y := by
    rw [M.evalNat1_def, CombTerm.compile_lam3]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1,
      CombTerm.eval_v2, toNat_not01_eq_zero_raw hC hA, ne_eq]
    rw [toNat_eqInd_eq_zero_raw hA, M.toNat_ofNat, ← M.evalNat1_def, not_not]
  let inRangeInd : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.val (M.opBddEx hC hA)) (.app (.app (.val neqVal) CombTerm.v2) .here))
        (.app CombTerm.v1 .here)).compile
  have hinRange_spec (f b : M.carrier (.base ⇒ .base)) (y : M.natCarrier) :
      M.evalNat1 (M.app (M.app inRangeInd f) b) y ≤ 1 ∧
        (M.evalNat1 (M.app (M.app inRangeInd f) b) y = 1 ↔
          ∃ t ≤ M.evalNat1 b y, M.evalNat1 f t = y) ∧
        (M.evalNat1 (M.app (M.app inRangeInd f) b) y = 0 ↔
          ∀ t ≤ M.evalNat1 b y, M.evalNat1 f t ≠ y) := by
    rw [M.evalNat1_def, CombTerm.compile_lam3]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1,
      CombTerm.eval_v2]
    refine ⟨toNat_bddEx_le_raw hC hA _ _, ?_, ?_⟩
    · rw [toNat_bddEx_eq_one_raw hC hA hQF, ← M.evalNat1_def]
      exact exists_congr fun t ↦ and_congr_right fun _ ↦ hneqVal_zero f y t
    · rw [toNat_bddEx_eq_zero_raw hC hA hQF, ← M.evalNat1_def]
      exact forall_congr' fun t ↦ imp_congr_right fun _ ↦ not_congr (hneqVal_zero f y t)
  let clause1Fail : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA))
        (.app (.app (.val (M.opImp01 hC hA))
          (.app (.val (M.opNot01 hC hA))
            (.app (.app (.app (.val inRangeInd) CombTerm.v3) CombTerm.v2) .here)))
          (.app (.app (.val (M.opEqInd hA))
            (.app (.app (.app (.val (M.opSeqAt hC hA)) (.val (M.ofNat 1))) CombTerm.v1) .here))
            (.val (M.ofNat 0))))).compile
  have hclause1_zero (f₁ b₁ : M.carrier (.base ⇒ .base)) (c m : M.natCarrier) :
      M.evalNat1 (M.app (M.app (M.app clause1Fail f₁) b₁) (M.ofNat c)) m = 0 ↔
        ((∀ t ≤ M.evalNat1 b₁ m, M.evalNat1 f₁ t ≠ m) → ExpArith.seqAt 1 c m = 0) := by
    rw [M.evalNat1_def, compile_lam4]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1,
      CombTerm.eval_v2, CombTerm.eval_v3, toNat_not01_eq_zero_raw hC hA,
      ne_zero_iff_eq_one (toNat_imp01_le_raw hC hA _ _), toNat_imp01_eq_one_raw hC hA, ne_eq,
      toNat_eqInd_eq_zero_raw hA, toNat_seqAt_raw hC hA hQF hI0, M.toNat_ofNat, not_not]
    rw [← M.evalNat1_def (f := M.app (M.app inRangeInd f₁) b₁), (hinRange_spec f₁ b₁ m).2.2]
  let clause2Wit : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA))
        (.app (.app (.val (M.opAnd01 hC hA))
          (.app (.app (.val (M.opEqInd hA)) (.app CombTerm.v3 .here)) CombTerm.v1))
          (.app (.val (M.opNot01 hC hA)) (.app CombTerm.v2 .here)))).compile
  have hclause2Wit_zero (f₁ inR₀ : M.carrier (.base ⇒ .base)) (m t : M.natCarrier) :
      M.evalNat1 (M.app (M.app (M.app clause2Wit f₁) inR₀) (M.ofNat m)) t = 0 ↔
        M.evalNat1 f₁ t = m ∧ M.evalNat1 inR₀ t = 0 := by
    rw [M.evalNat1_def, compile_lam4]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1,
      CombTerm.eval_v2, CombTerm.eval_v3, toNat_not01_eq_zero_raw hC hA,
      ne_zero_iff_eq_one (toNat_and01_le_raw hC hA _ _), toNat_and01_eq_one_raw hC hA, ne_eq,
      not_not]
    rw [toNat_eqInd_eq_zero_raw hA, M.toNat_ofNat, ← M.evalNat1_def, ← M.evalNat1_def, not_not]
  let clause2Fail : M.carrier
      ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA))
        (.app (.app (.val (M.opImp01 hC hA))
          (.app (.app (.val (M.opBddEx hC hA))
            (.app (.app (.app (.val clause2Wit) CombTerm.v4) CombTerm.v2) .here))
            (.app CombTerm.v3 .here)))
          (.app (.app (.val (M.opEqInd hA))
            (.app (.app (.app (.val (M.opSeqAt hC hA)) (.val (M.ofNat 1))) CombTerm.v1) .here))
            (.val (M.ofNat 1))))).compile
  have hclause2_zero (f₀ f₁ b₀ b₁ : M.carrier (.base ⇒ .base)) (c m : M.natCarrier) :
      M.evalNat1 (M.app (M.app (M.app (M.app clause2Fail f₁) b₁)
          (M.app (M.app inRangeInd f₀) b₀)) (M.ofNat c)) m = 0 ↔
        ((∃ t ≤ M.evalNat1 b₁ m, M.evalNat1 f₁ t = m ∧
            ∀ s ≤ M.evalNat1 b₀ t, M.evalNat1 f₀ s ≠ t) →
          ExpArith.seqAt 1 c m = 1) := by
    rw [M.evalNat1_def, compile_lam5]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1,
      CombTerm.eval_v2, CombTerm.eval_v3, CombTerm.eval_v4, toNat_not01_eq_zero_raw hC hA,
      ne_zero_iff_eq_one (toNat_imp01_le_raw hC hA _ _), toNat_imp01_eq_one_raw hC hA,
      ne_zero_iff_eq_one (toNat_bddEx_le_raw hC hA _ _), toNat_bddEx_eq_one_raw hC hA hQF,
      ne_eq, toNat_eqInd_eq_zero_raw hA, toNat_seqAt_raw hC hA hQF hI0, M.toNat_ofNat,
      ← M.evalNat1_def (f := b₁), not_not]
    refine imp_congr_left (exists_congr fun t ↦ and_congr_right fun _ ↦ ?_)
    rw [hclause2Wit_zero, (hinRange_spec f₀ b₀ t).2.2]
  let pairFail : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA))
        (.app (.app (.val (M.opImp01 hC hA))
          (.app (.app (.val (M.opAnd01 hC hA))
            (.app (.app (.val (M.opEqInd hA))
              (.app (.app (.app (.val (M.opSeqAt hC hA)) (.val (M.ofNat 1))) CombTerm.v2)
                CombTerm.v1)) (.val (M.ofNat 0))))
            (.app (.app (.val (M.opEqInd hA))
              (.app (.app (.app (.val (M.opSeqAt hC hA)) (.val (M.ofNat 1))) CombTerm.v2)
                .here)) (.val (M.ofNat 1)))))
          (.app (.app (.val (M.opAnd01 hC hA))
            (.app (.val (M.opNot01 hC hA))
              (.app (.app (.val (M.opEqInd hA)) (.app CombTerm.v3 CombTerm.v1)) .here)))
            (.app (.val (M.opNot01 hC hA))
              (.app (.app (.val (M.opEqInd hA)) (.app CombTerm.v3 .here)) CombTerm.v1))))).compile
  have hpair_zero (comp10 : M.carrier (.base ⇒ .base)) (c m n : M.natCarrier) :
      M.evalNat1 (M.app (M.app (M.app pairFail comp10) (M.ofNat c)) (M.ofNat m)) n = 0 ↔
        (ExpArith.seqAt 1 c m = 0 ∧ ExpArith.seqAt 1 c n = 1 →
          M.evalNat1 comp10 m ≠ n ∧ M.evalNat1 comp10 n ≠ m) := by
    rw [M.evalNat1_def, compile_lam4]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1,
      CombTerm.eval_v2, CombTerm.eval_v3, toNat_not01_eq_zero_raw hC hA,
      toNat_imp01_ne_zero_raw hC hA, toNat_and01_ne_zero_raw hC hA,
      toNat_eqInd_eq_zero_raw hA, toNat_seqAt_raw hC hA hQF hI0, M.toNat_ofNat, ne_eq, not_not]
    simp only [← M.evalNat1_def]
  let rowFail : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA))
        (.app (.app (.val (M.opBddAll hC hA))
          (.app (.app (.app (.val pairFail) CombTerm.v3) CombTerm.v2) .here))
          CombTerm.v1)).compile
  have hrow_zero (comp10 : M.carrier (.base ⇒ .base)) (c B m : M.natCarrier) :
      M.evalNat1 (M.app (M.app (M.app rowFail comp10) (M.ofNat c)) (M.ofNat B)) m = 0 ↔
        ∀ n ≤ B, ExpArith.seqAt 1 c m = 0 ∧ ExpArith.seqAt 1 c n = 1 →
          M.evalNat1 comp10 m ≠ n ∧ M.evalNat1 comp10 n ≠ m := by
    rw [M.evalNat1_def, compile_lam4]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1,
      CombTerm.eval_v2, CombTerm.eval_v3, toNat_not01_eq_zero_raw hC hA,
      toNat_bddAll_ne_zero_raw hC hA hQF, M.toNat_ofNat]
    exact forall_congr' fun n ↦ imp_congr_right fun _ ↦ hpair_zero comp10 c m n
  let banachTreeOp : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      let N := CombTerm.app (.val (M.opMUnpair1 hC hA)) .here
      let c := CombTerm.app (.val (M.opMUnpair2 hC hA)) .here
      let B := CombTerm.app (.app (.val (M.opSub hC hA)) N) (.val (M.ofNat 1))
      let inR₀ := CombTerm.app (.app (.val inRangeInd) CombTerm.v4) CombTerm.v2
      let comp10 := CombTerm.app (.app (.val (M.combB hC .base .base .base)) CombTerm.v3)
        CombTerm.v4
      .app (.app (.val (M.opAnd01 hC hA))
        (.app (.val (M.opNot01 hC hA))
          (.app (.app (.val (M.opLeInd hA)) (.app (.val (M.opExp2 hA)) N)) c)))
        (.app (.app (.val (M.opImp01 hC hA))
          (.app (.app (.val (M.opLeInd hA)) (.val (M.ofNat 1))) N))
          (.app (.app (.val (M.opAnd01 hC hA))
            (.app (.app (.val (M.opBddAll hC hA))
              (.app (.app (.app (.val clause1Fail) CombTerm.v3) CombTerm.v1) c)) B))
            (.app (.app (.val (M.opAnd01 hC hA))
              (.app (.app (.val (M.opBddAll hC hA))
                (.app (.app (.app (.app (.val clause2Fail) CombTerm.v3) CombTerm.v1) inR₀) c)) B))
              (.app (.app (.val (M.opBddAll hC hA))
                (.app (.app (.app (.val rowFail) comp10) c) B)) B))))).compile
  have htree_mem (f₀ f₁ b₀ b₁ : M.carrier (.base ⇒ .base)) (N c : M.natCarrier) :
      M.evalNat1 (M.app (M.app (M.app (M.app banachTreeOp f₀) f₁) b₀) b₁)
          (ExpArith.mPair N c) = 1 ↔
        c < ExpArith.exp2 N ∧
          (∀ m < N, (∀ t ≤ M.evalNat1 b₁ m, M.evalNat1 f₁ t ≠ m) → ExpArith.seqAt 1 c m = 0) ∧
          (∀ m < N, (∃ t ≤ M.evalNat1 b₁ m, M.evalNat1 f₁ t = m ∧
              ∀ s ≤ M.evalNat1 b₀ t, M.evalNat1 f₀ s ≠ t) → ExpArith.seqAt 1 c m = 1) ∧
          (∀ m < N, ∀ n < N, ExpArith.seqAt 1 c m = 0 → ExpArith.seqAt 1 c n = 1 →
            M.evalNat1 f₁ (M.evalNat1 f₀ m) ≠ n) ∧
          (∀ m < N, ∀ n < N, ExpArith.seqAt 1 c m = 0 → ExpArith.seqAt 1 c n = 1 →
            M.evalNat1 f₁ (M.evalNat1 f₀ n) ≠ m) := by
    have hcomp10_ev (x : M.natCarrier) :
        M.evalNat1 (M.app (M.app (M.combB hC .base .base .base) f₁) f₀) x =
          M.evalNat1 f₁ (M.evalNat1 f₀ x) := by
      simp only [M.evalNat1_def, M.app_combB, M.ofNat_toNat]
    rw [M.evalNat1_def, compile_lam5]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1,
      CombTerm.eval_v2, CombTerm.eval_v3, CombTerm.eval_v4,
      app_mUnpair1_raw hC hA hQF hI0, app_mUnpair2_raw hC hA hQF hI0,
      app_sub_raw hC hA hQF, app_exp2_raw hA,
      toNat_and01_eq_one_raw hC hA, toNat_and01_ne_zero_raw hC hA, ne_eq,
      toNat_not01_eq_zero_raw hC hA, toNat_leInd_eq_zero_raw hA,
      toNat_imp01_ne_zero_raw hC hA, toNat_bddAll_ne_zero_raw hC hA hQF,
      M.toNat_ofNat, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0, not_not]
    refine and_congr_right fun _ ↦ ?_
    rcases eq_or_lt_of_le (zero_le : (0 : M.natCarrier) ≤ N) with rfl | hN_pos
    · simp
    · have h1N : 1 ≤ N := one_le_of_ne_zero hN_pos.ne'
      have hlt_iff (x : M.natCarrier) : x ≤ ExpArith.subM N 1 ↔ x < N := by
        conv_rhs => rw [← ExpArith.subM_add_cancel h1N]
        exact ExpArith.lt_add_one_iff.symm
      rw [not_lt, imp_iff_right h1N]
      simp only [hclause1_zero, hclause2_zero, hrow_zero, hcomp10_ev, hlt_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      constructor
      · intro hpair
        exact ⟨fun m hm n hn h0 h1 ↦ (hpair m hm n hn ⟨h0, h1⟩).1,
          fun m hm n hn h0 h1 ↦ (hpair m hm n hn ⟨h0, h1⟩).2⟩
      · rintro ⟨h3, h4⟩ m hm n hn ⟨h0, h1⟩
        exact ⟨h3 m hm n hn h0 h1, h4 m hm n hn h0 h1⟩
  have htree_isTree (f₀ f₁ b₀ b₁ : M.carrier (.base ⇒ .base)) :
      M.IsCodedBinTree (M.app (M.app (M.app (M.app banachTreeOp f₀) f₁) b₀) b₁) := by
    intro N c hc hTc
    refine ⟨fun i _ ↦ by simpa only [ExpArith.exp2_one] using ExpArith.seqAt_lt hI0 1 c i,
      fun k hkN ↦ ?_⟩
    obtain ⟨_, hc1, hc2, hc3, hc4⟩ := (htree_mem f₀ f₁ b₀ b₁ N c).mp hTc
    refine (htree_mem f₀ f₁ b₀ b₁ k (ExpArith.seqPrefix 1 c k)).mpr
      ⟨by simpa only [one_mul] using ExpArith.seqPrefix_lt hI0 1 c k,
       fun m hm h ↦ ?_, fun m hm h ↦ ?_, fun m hm n hn h0 h1 ↦ ?_, fun m hm n hn h0 h1 ↦ ?_⟩
    · rw [ExpArith.seqAt_seqPrefix hI0 hm]; exact hc1 m (lt_of_lt_of_le hm hkN) h
    · rw [ExpArith.seqAt_seqPrefix hI0 hm]; exact hc2 m (lt_of_lt_of_le hm hkN) h
    · rw [ExpArith.seqAt_seqPrefix hI0 hm] at h0; rw [ExpArith.seqAt_seqPrefix hI0 hn] at h1
      exact hc3 m (lt_of_lt_of_le hm hkN) n (lt_of_lt_of_le hn hkN) h0 h1
    · rw [ExpArith.seqAt_seqPrefix hI0 hm] at h0; rw [ExpArith.seqAt_seqPrefix hI0 hn] at h1
      exact hc4 m (lt_of_lt_of_le hm hkN) n (lt_of_lt_of_le hn hkN) h0 h1
  let bBOp : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      let tree := CombTerm.app (.app (.app (.app (.val banachTreeOp) CombTerm.v4) CombTerm.v3)
        CombTerm.v2) CombTerm.v1
      let branch := CombTerm.app (.val WKL) tree
      .app (.app (.app (.val (M.opIte01 hC hA)) (.app branch .here))
        (.app (.app (.val (M.opBddMin hC hA)) (.app (.app (.val neqVal) CombTerm.v3) .here))
          (.app CombTerm.v1 .here)))
        (.app CombTerm.v4 .here)).compile
  refine ⟨bBOp, fun f₀ f₁ b₀ b₁ hf₀_inj hf₁_inj hb₀_bd hb₁_bd ↦ ?_⟩
  set T := M.app (M.app (M.app (M.app banachTreeOp f₀) f₁) b₀) b₁
  have hmem_iff_prefix (N c : M.natCarrier) :
      M.evalNat1 T (ExpArith.mPair N c) = 1 ↔
        c < ExpArith.exp2 N ∧
          IsBanachPrefix (M.evalNat1 f₀) (M.evalNat1 f₁) (M.evalNat1 b₁) N c := by
    rw [htree_mem, isBanachPrefix_iff]
    refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ Iff.rfl)
    · refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ imp_congr_left ?_
      rw [Set.mem_range, isRangeBound_iff.mp hb₁_bd m]; push Not; rfl
    · refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ imp_congr_left ?_
      refine exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      rw [Set.mem_range, isRangeBound_iff.mp hb₀_bd t]; push Not; rfl
  have hT_inf : M.IsInfCodedBinTree T := by
    refine ⟨htree_isTree f₀ f₁ b₀ b₁, fun N ↦ ?_⟩
    have hr₀ : Set.range (M.evalNat1 f₀) ∈ M.omegaModel := range_mem_of_isRangeBound
      hRCA.modelsRCA0.1 (hRCA.isCodedFun_evalNat1 f₀) (hRCA.isCodedFun_evalNat1 b₀) hb₀_bd
    have hr₁ : Set.range (M.evalNat1 f₁) ∈ M.omegaModel := range_mem_of_isRangeBound
      hRCA.modelsRCA0.1 (hRCA.isCodedFun_evalNat1 f₁) (hRCA.isCodedFun_evalNat1 b₁) hb₁_bd
    obtain ⟨c, hc_lt, hpref⟩ := banachTree_inf hRCA.modelsRCA0
      (hRCA.isCodedFun_evalNat1 f₀) (hRCA.isCodedFun_evalNat1 f₁) (hRCA.isCodedFun_evalNat1 b₁)
      hr₀ hr₁ hf₀_inj hf₁_inj N
    exact ⟨c, hc_lt, (hmem_iff_prefix N c).mpr ⟨hc_lt, hpref⟩⟩
  set p := M.app WKL T
  obtain ⟨hp_bin, hp_br⟩ := hWKL_spec T hT_inf
  have hp_cl1 (m : M.natCarrier) (hm : m ∉ Set.range (M.evalNat1 f₁)) : M.evalNat1 p m = 0 := by
    obtain ⟨c, _, hseq, hTc⟩ := hp_br (m + 1)
    obtain ⟨hc1, _, _, _⟩ := isBanachPrefix_iff.mp ((hmem_iff_prefix (m + 1) c).mp hTc).2
    rw [← hseq m (ExpArith.lt_add_one m)]
    exact hc1 m (ExpArith.lt_add_one m) hm
  have hp_cl2 (m : M.natCarrier)
      (hm : ∃ t ≤ M.evalNat1 b₁ m, M.evalNat1 f₁ t = m ∧ t ∉ Set.range (M.evalNat1 f₀)) :
      M.evalNat1 p m = 1 := by
    obtain ⟨c, _, hseq, hTc⟩ := hp_br (m + 1)
    obtain ⟨_, hc2, _, _⟩ := isBanachPrefix_iff.mp ((hmem_iff_prefix (m + 1) c).mp hTc).2
    rw [← hseq m (ExpArith.lt_add_one m)]
    exact hc2 m (ExpArith.lt_add_one m) hm
  have hp_cl34 (m n : M.natCarrier) (hm0 : M.evalNat1 p m = 0) (hn1 : M.evalNat1 p n = 1) :
      M.evalNat1 f₁ (M.evalNat1 f₀ m) ≠ n ∧ M.evalNat1 f₁ (M.evalNat1 f₀ n) ≠ m := by
    let N := max m n + 1
    have hmN : m < N := ExpArith.lt_add_one_iff.mpr (le_max_left m n)
    have hnN : n < N := ExpArith.lt_add_one_iff.mpr (le_max_right m n)
    obtain ⟨c, _, hseq, hTc⟩ := hp_br N
    obtain ⟨_, _, hc3, hc4⟩ := isBanachPrefix_iff.mp ((hmem_iff_prefix N c).mp hTc).2
    have hcm0 : ExpArith.seqAt 1 c m = 0 := (hseq m hmN).trans hm0
    have hcn1 : ExpArith.seqAt 1 c n = 1 := (hseq n hnN).trans hn1
    exact ⟨hc3 m hmN n hnN hcm0 hcn1, hc4 m hmN n hnN hcm0 hcn1⟩
  set h := M.app (M.app (M.app (M.app bBOp f₀) f₁) b₀) b₁
  have hh_ev (n : M.natCarrier) :
      M.evalNat1 h n =
        if M.evalNat1 p n = 0 then M.evalNat1 f₀ n
        else M.toNat (M.app (M.app (M.opBddMin hC hA) (M.app (M.app neqVal f₁) (M.ofNat n)))
          (M.ofNat (M.evalNat1 b₁ n))) := by
    rw [M.evalNat1_def, compile_lam5]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1,
      CombTerm.eval_v2, CombTerm.eval_v3, CombTerm.eval_v4, toNat_ite01 hC hA]
    change (if M.evalNat1 p n = 0 then M.evalNat1 f₀ n else _) = _
    congr 2; rw [← M.ofNat_toNat (M.app b₁ (M.ofNat n)), ← M.evalNat1_def]
  have hh_p1 (n : M.natCarrier) (hp1 : M.evalNat1 p n = 1) :
      M.evalNat1 f₁ (M.evalNat1 h n) = n := by
    rw [hh_ev]
    split_ifs with h0
    · exact absurd (h0.symm.trans hp1) zero_ne_one
    · have hmem : n ∈ Set.range (M.evalNat1 f₁) :=
        by_contra fun hnot ↦ absurd ((hp_cl1 n hnot).symm.trans hp1) zero_ne_one
      obtain ⟨t, htb, hft⟩ := (isRangeBound_iff.mp hb₁_bd n).mp hmem
      obtain ⟨_, _, hiff, _⟩ := M.opBddMin_spec hC hA hQF
        (M.app (M.app neqVal f₁) (M.ofNat n)) (M.evalNat1 b₁ n)
      exact (hneqVal_zero f₁ n _).mp (hiff.mpr ⟨t, htb, (hneqVal_zero f₁ n t).mpr hft⟩)
  have hh_prop (m n : M.natCarrier) (hmn : M.evalNat1 h m = n) :
      M.evalNat1 f₀ m = n ∨ M.evalNat1 f₁ n = m := by
    by_cases hp0 : M.evalNat1 p m = 0
    · rw [hh_ev] at hmn; split_ifs at hmn; exact Or.inl hmn
    · exact Or.inr (hmn ▸ hh_p1 m (eq_one_of_le_one_of_ne_zero (hp_bin m) hp0))
  refine ⟨⟨fun m₁ m₂ heq ↦ ?_, fun y ↦ ?_⟩, hh_prop⟩
  · by_cases h1 : M.evalNat1 p m₁ = 0 <;> by_cases h2 : M.evalNat1 p m₂ = 0
    · rw [hh_ev, hh_ev] at heq; split_ifs at heq; exact hf₀_inj heq
    · have hp₂1 := eq_one_of_le_one_of_ne_zero (hp_bin m₂) h2
      have hf0_eq : M.evalNat1 f₀ m₁ = M.evalNat1 h m₂ := by
        rw [← heq, hh_ev]; split_ifs; rfl
      exact ((hp_cl34 m₁ m₂ h1 hp₂1).1 (hf0_eq ▸ hh_p1 m₂ hp₂1)).elim
    · have hp₁1 := eq_one_of_le_one_of_ne_zero (hp_bin m₁) h1
      have hf0_eq : M.evalNat1 f₀ m₂ = M.evalNat1 h m₁ := by
        rw [heq, hh_ev]; split_ifs; rfl
      exact ((hp_cl34 m₂ m₁ h2 hp₁1).1 (hf0_eq ▸ hh_p1 m₁ hp₁1)).elim
    · have hp₁1 := eq_one_of_le_one_of_ne_zero (hp_bin m₁) h1
      have hp₂1 := eq_one_of_le_one_of_ne_zero (hp_bin m₂) h2
      rw [← hh_p1 m₁ hp₁1, heq, hh_p1 m₂ hp₂1]
  · by_cases hy : y ∈ Set.range (M.evalNat1 f₀)
    · obtain ⟨x, rfl⟩ := hy
      by_cases hpx : M.evalNat1 p x = 0
      · exact ⟨x, by rw [hh_ev]; split_ifs; rfl⟩
      · have hpx1 := eq_one_of_le_one_of_ne_zero (hp_bin x) hpx
        let m := M.evalNat1 f₁ (M.evalNat1 f₀ x)
        have hpm1 : M.evalNat1 p m = 1 := eq_one_of_le_one_of_ne_zero (hp_bin m)
          fun hpm0 ↦ (hp_cl34 m x hpm0 hpx1).2 rfl
        exact ⟨m, hf₁_inj (hh_p1 m hpm1)⟩
    · let m := M.evalNat1 f₁ y
      obtain ⟨t, htb, hft⟩ := (isRangeBound_iff.mp hb₁_bd m).mp ⟨y, rfl⟩
      have hty : t = y := hf₁_inj hft
      have hpm1 : M.evalNat1 p m = 1 := hp_cl2 m ⟨y, hty ▸ htb, rfl, hy⟩
      exact ⟨m, hf₁_inj (hh_p1 m hpm1)⟩

end BoundedBanachNat

section BoundingAndUnboundedBanachNat

/-- Predicate asserting that `B` is a bounding functional $\mathsf{b}$ on `M`: for every sequence
$f$, $\mathsf{b}(f)$ is a range-bounding function for $f$. -/
@[expose] def IsBoundingFunctional (M : TypeStructure)
    (B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  ∀ f : M.carrier (.base ⇒ .base), IsRangeBound (M.evalNat1 f) (M.evalNat1 (M.app B f))

/-- Definitional unfolding of `IsBoundingFunctional`. -/
theorem isBoundingFunctional_def (M : TypeStructure)
    (B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) :
    IsBoundingFunctional M B =
      ∀ f : M.carrier (.base ⇒ .base), IsRangeBound (M.evalNat1 f) (M.evalNat1 (M.app B f)) := rfl

/-- Equivalence characterization of `IsBoundingFunctional`. -/
@[simp, grind =] theorem isBoundingFunctional_iff {M : TypeStructure}
    {B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    IsBoundingFunctional M B ↔
      ∀ f : M.carrier (.base ⇒ .base), IsRangeBound (M.evalNat1 f) (M.evalNat1 (M.app B f)) :=
  Iff.rfl

/-- Skolemized bounding functional principle $(\mathsf{b})$ on `M`. -/
@[expose] def ModelsBoundingFunctional (M : TypeStructure) : Prop :=
  ∃ B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), IsBoundingFunctional M B

/-- Definitional unfolding of `ModelsBoundingFunctional`. -/
theorem modelsBoundingFunctional_def (M : TypeStructure) :
    ModelsBoundingFunctional M =
      ∃ B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), IsBoundingFunctional M B := rfl

/-- Equivalence characterization of `ModelsBoundingFunctional`. -/
@[simp, grind =] theorem modelsBoundingFunctional_iff {M : TypeStructure} :
    ModelsBoundingFunctional M ↔
      ∃ B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), IsBoundingFunctional M B := Iff.rfl

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ implies the bounding functional principle
$(\mathsf{b})$ via Kohlenbach's search functional $\mu_0$. -/
theorem modelsBoundingFunctional_of_modelsExists2 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hE2 : M.ModelsExists2) : ModelsBoundingFunctional M := by
  obtain ⟨hC, hA, _, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  obtain ⟨μ₀, hμ₀⟩ := (modelsExists2_iff_modelsMu0 hRCA).mp hE2
  let zOp : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base) :=
    (CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val (M.opNot01 hC hA))
        (.app (.app (.val (M.opEqInd hA)) (.app CombTerm.v2 .here)) CombTerm.v1)).compile
  have hz_zero (f : M.carrier (.base ⇒ .base)) (n m : M.natCarrier) :
      M.evalNat1 (M.app (M.app zOp f) (M.ofNat n)) m = 0 ↔ M.evalNat1 f m = n := by
    rw [M.evalNat1_def, CombTerm.compile_lam3]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1,
      CombTerm.eval_v2, toNat_not01_eq_zero_raw hC hA, ne_eq]
    rw [toNat_eqInd_eq_zero_raw hA, M.toNat_ofNat, ← M.evalNat1_def, not_not]
  let bOp : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.val μ₀) (.app (.app (.val zOp) CombTerm.v1) .here)).compile
  refine ⟨bOp, fun f n ↦ ⟨fun ⟨m, hfm⟩ ↦ ?_, fun ⟨t, _, hft⟩ ↦ ⟨t, hft⟩⟩⟩
  have hb_ev : M.evalNat1 (M.app bOp f) n = M.evalApp2 μ₀ (M.app (M.app zOp f) (M.ofNat n)) := by
    rw [M.evalNat1_def, CombTerm.compile_lam2]; rfl
  refine ⟨M.evalNat1 (M.app bOp f) n, le_rfl, ?_⟩
  rw [hb_ev, ← hz_zero]
  exact hμ₀ _ ⟨m, (hz_zero f n m).mpr hfm⟩

/-- Predicate asserting that `B` is an unbounded Banach functional $\mathsf{B}_{\mathbb{N}}$ on `M`:
for every pair of injections $f_0, f_1$, $h = \mathsf{B}_{\mathbb{N}}(f_0, f_1)$ is a bijection
satisfying $h(m) = n \to f_0(m) = n \lor f_1(n) = m$. -/
@[expose] def IsBanachNatFunctional (M : TypeStructure)
    (B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  ∀ f₀ f₁ : M.carrier (.base ⇒ .base),
    Function.Injective (M.evalNat1 f₀) → Function.Injective (M.evalNat1 f₁) →
    Function.Bijective (M.evalNat1 (M.app (M.app B f₀) f₁)) ∧
      ∀ m n : M.natCarrier, M.evalNat1 (M.app (M.app B f₀) f₁) m = n →
        M.evalNat1 f₀ m = n ∨ M.evalNat1 f₁ n = m

/-- Definitional unfolding of `IsBanachNatFunctional`. -/
theorem isBanachNatFunctional_def (M : TypeStructure)
    (B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base))) :
    IsBanachNatFunctional M B =
      ∀ f₀ f₁ : M.carrier (.base ⇒ .base),
        Function.Injective (M.evalNat1 f₀) → Function.Injective (M.evalNat1 f₁) →
        Function.Bijective (M.evalNat1 (M.app (M.app B f₀) f₁)) ∧
          ∀ m n : M.natCarrier, M.evalNat1 (M.app (M.app B f₀) f₁) m = n →
            M.evalNat1 f₀ m = n ∨ M.evalNat1 f₁ n = m := rfl

/-- Equivalence characterization of `IsBanachNatFunctional`. -/
@[simp, grind =] theorem isBanachNatFunctional_iff {M : TypeStructure}
    {B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base))} :
    IsBanachNatFunctional M B ↔
      ∀ f₀ f₁ : M.carrier (.base ⇒ .base),
        Function.Injective (M.evalNat1 f₀) → Function.Injective (M.evalNat1 f₁) →
        Function.Bijective (M.evalNat1 (M.app (M.app B f₀) f₁)) ∧
          ∀ m n : M.natCarrier, M.evalNat1 (M.app (M.app B f₀) f₁) m = n →
            M.evalNat1 f₀ m = n ∨ M.evalNat1 f₁ n = m := Iff.rfl

/-- Skolemized unbounded Banach principle $(\mathsf{B}_{\mathbb{N}})$ on `M`. -/
@[expose] def ModelsBanachNat (M : TypeStructure) : Prop :=
  ∃ B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)),
    IsBanachNatFunctional M B

/-- Definitional unfolding of `ModelsBanachNat`. -/
theorem modelsBanachNat_def (M : TypeStructure) :
    ModelsBanachNat M =
      ∃ B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)),
        IsBanachNatFunctional M B := rfl

/-- Equivalence characterization of `ModelsBanachNat`. -/
@[simp, grind =] theorem modelsBanachNat_iff {M : TypeStructure} :
    ModelsBanachNat M ↔
      ∃ B : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)),
        IsBanachNatFunctional M B := Iff.rfl

/-- In any combinatory-complete `TypeStructure`, the unbounded Banach principle
$(\mathsf{B}_{\mathbb{N}})$ implies its bounded restriction $(\mathsf{bB}_{\mathbb{N}})$. -/
theorem ModelsBanachNat.modelsBoundedBanachNat {M : TypeStructure} (hC : M.HasCombinators)
    (hB : ModelsBanachNat M) : ModelsBoundedBanachNat M := by
  obtain ⟨B, hB_spec⟩ := hB
  refine ⟨(CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.val B) CombTerm.v3) CombTerm.v2).compile,
    fun f₀ f₁ b₀ b₁ hf₀ hf₁ _ _ ↦ ?_⟩
  rw [compile_lam4]; exact hB_spec f₀ f₁ hf₀ hf₁

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ implies the unbounded Banach principle
$(\mathsf{B}_{\mathbb{N}})$ by composing $\mathsf{bB}_{\mathbb{N}}$ with the bounding functional
$\mathsf{b}$. -/
theorem modelsBanachNat_of_modelsExists2 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hE2 : M.ModelsExists2) : ModelsBanachNat M := by
  have hC := hRCA.1
  obtain ⟨bB, hbB⟩ := modelsBoundedBanachNat_of_modelsWKL hRCA
    ((modelsExists2_iff_modelsWKL hRCA).mp hE2)
  obtain ⟨bOp, hbOp⟩ := modelsBoundingFunctional_of_modelsExists2 hRCA hE2
  refine ⟨(CombTerm.lam hC <| CombTerm.lam hC <|
      .app (.app (.app (.app (.val bB) CombTerm.v1) .here) (.app (.val bOp) CombTerm.v1))
        (.app (.val bOp) .here)).compile,
    fun f₀ f₁ hf₀ hf₁ ↦ ?_⟩
  rw [CombTerm.compile_lam2]
  exact hbB f₀ f₁ (M.app bOp f₀) (M.app bOp f₁) hf₀ hf₁ (hbOp f₀) (hbOp f₁)

end BoundingAndUnboundedBanachNat

section BoundedBanachImpliesLLPO

/-- Over $\mathsf{RCA}_0^\omega$, the bounded Banach principle $(\mathsf{bB}_{\mathbb{N}})$ implies
$(\mathsf{LLPO})$ by constructing bounded injections $f_0, f_1$ from $g$ whose Banach bijections
encode $(\mathsf{LLPOmin})(g)$ at input $1$. -/
theorem modelsLLPO_of_modelsBoundedBanachNat {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hbB_princ : ModelsBoundedBanachNat M) : ModelsLLPO M := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨bB, hbB⟩ := hbB_princ
  let F₀Op : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      let n := CombTerm.here (σ := .base)
      let g := CombTerm.v1 (σ₁ := .base ⇒ .base)
      let nAdd2 := CombTerm.app (.app (.val (M.opAdd hA)) n) (.val (M.ofNat 2))
      let nSub2 := CombTerm.app (.app (.val (M.opSub hC hA)) n) (.val (M.ofNat 2))
      let ex := CombTerm.app (.app (.val (M.opBddEx hC hA)) g) nSub2
      let s := CombTerm.app (.app (.val (M.opBddMin hC hA)) g) nSub2
      let sAdd2 := CombTerm.app (.app (.val (M.opAdd hA)) s) (.val (M.ofNat 2))
      let sAdd3 := CombTerm.app (.app (.val (M.opAdd hA)) s) (.val (M.ofNat 3))
      let evBr := CombTerm.app (.app (.app (.val (M.opIte01 hC hA))
        (.app (.app (.val (M.opEqInd hA)) sAdd3) n)) nSub2) n
      let odBr := CombTerm.app (.app (.app (.val (M.opIte01 hC hA))
        (.app (.app (.val (M.opEqInd hA)) sAdd2) n)) nSub2) n
      let witBr := CombTerm.app (.app (.app (.val (M.opIte01 hC hA))
        (.app (.val (M.opMod2 hC hA)) s)) odBr) evBr
      let oddGe3Br := CombTerm.app (.app (.app (.val (M.opIte01 hC hA)) ex) witBr) nSub2
      let oddBr := CombTerm.app (.app (.app (.val (M.opIte01 hC hA))
        (.app (.app (.val (M.opEqInd hA)) n) (.val (M.ofNat 1)))) (.val (M.ofNat 0))) oddGe3Br
      .app (.app (.app (.val (M.opIte01 hC hA))
        (.app (.val (M.opMod2 hC hA)) n)) oddBr) nAdd2).compile
  let F₁Op : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (CombTerm.lam hC <| CombTerm.lam hC <|
      let n := CombTerm.here (σ := .base)
      let g := CombTerm.v1 (σ₁ := .base ⇒ .base)
      let nAdd2 := CombTerm.app (.app (.val (M.opAdd hA)) n) (.val (M.ofNat 2))
      let nSub2 := CombTerm.app (.app (.val (M.opSub hC hA)) n) (.val (M.ofNat 2))
      let ex := CombTerm.app (.app (.val (M.opBddEx hC hA)) g) nSub2
      let s := CombTerm.app (.app (.val (M.opBddMin hC hA)) g) nSub2
      let sAdd2 := CombTerm.app (.app (.val (M.opAdd hA)) s) (.val (M.ofNat 2))
      let odBr := CombTerm.app (.app (.app (.val (M.opIte01 hC hA))
        (.app (.app (.val (M.opEqInd hA)) sAdd2) n)) n) nAdd2
      let witBr := CombTerm.app (.app (.app (.val (M.opIte01 hC hA))
        (.app (.val (M.opMod2 hC hA)) s)) odBr) nAdd2
      let oddGe3Br := CombTerm.app (.app (.app (.val (M.opIte01 hC hA)) ex) witBr) n
      let oddBr := CombTerm.app (.app (.app (.val (M.opIte01 hC hA))
        (.app (.app (.val (M.opEqInd hA)) n) (.val (M.ofNat 1)))) (.val (M.ofNat 1))) oddGe3Br
      .app (.app (.app (.val (M.opIte01 hC hA))
        (.app (.val (M.opMod2 hC hA)) n)) oddBr) n).compile
  have h2_le_of_oddGe3 {n : M.natCarrier} (hod : IsOddGe3M n) :
      ExpArith.subM n 2 + 2 = n ∧ ∀ t : M.natCarrier, t + 2 ≤ n ↔ t ≤ ExpArith.subM n 2 := by
    obtain ⟨m, hm⟩ := (isOddGe3M_iff n).mp hod
    have h2n : 2 ≤ n := by rw [← hm, two_mul_add_three_eq]; exact le_add_self
    have hcan : ExpArith.subM n 2 + 2 = n := ExpArith.subM_add_cancel h2n
    refine ⟨hcan, fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ hcan ▸ add_le_add ht le_rfl⟩⟩
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge ht (hcan ▸ add_lt_add_of_lt_of_le hgt le_rfl)
  have hleast_spec (g : M.carrier (.base ⇒ .base)) {n : M.natCarrier} (hod : IsOddGe3M n)
      (hex : ∃ t ≤ ExpArith.subM n 2, M.evalNat1 g t = 0) :
      IsLeastUnder (fun t ↦ M.evalNat1 g t = 0) n
        (M.toNat (M.app (M.app (M.opBddMin hC hA) g) (M.ofNat (ExpArith.subM n 2)))) := by
    obtain ⟨_, hiff_le⟩ := h2_le_of_oddGe3 hod
    obtain ⟨hle, hmin, hiff, _⟩ := M.opBddMin_spec hC hA hQF g (ExpArith.subM n 2)
    exact isLeastUnder_iff.mpr ⟨(hiff_le _).mpr hle, hiff.mpr hex, hmin⟩
  have hQ_least (g : M.carrier (.base ⇒ .base)) (n : M.natCarrier)
      (hex : ∃ t : M.natCarrier, t + 2 ≤ n ∧ M.evalNat1 g t = 0) :
      ∃ s : M.natCarrier, IsLeastUnder (fun t ↦ M.evalNat1 g t = 0) n s := by
    obtain ⟨t₀, ht₀_le, hgt₀⟩ := hex
    obtain ⟨_, hmin, hiff, _⟩ := M.opBddMin_spec hC hA hQF g n
    set s := M.toNat (M.app (M.app (M.opBddMin hC hA) g) (M.ofNat n))
    have hgs : M.evalNat1 g s = 0 := hiff.mpr ⟨t₀, le_trans le_self_add ht₀_le, hgt₀⟩
    have hst₀ : s ≤ t₀ := not_lt.mp fun hlt ↦ hmin t₀ hlt hgt₀
    exact ⟨s, isLeastUnder_iff.mpr ⟨le_trans (add_le_add hst₀ le_rfl) ht₀_le, hgs, hmin⟩⟩
  have hF₀_eq (g : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
      M.evalNat1 (M.app F₀Op g) n = b10F0 (fun t ↦ M.evalNat1 g t = 0) n := by
    symm; refine (b10F0_rel_iff hI0 (hQ_least g) n _).mpr ?_
    rw [M.evalNat1_def, CombTerm.compile_lam2]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1]
    set nSub2 := M.app (M.app (M.opSub hC hA) (M.ofNat n)) (M.ofNat 2)
    have hnSub2 : M.toNat nSub2 = ExpArith.subM n 2 := by
      simp only [nSub2, toNat_sub_raw hC hA hQF, M.toNat_ofNat]
    have hmod_n : M.toNat (M.app (M.opMod2 hC hA) (M.ofNat n)) = ExpArith.modM n 2 := by
      simp only [toNat_mod2_raw hC hA hQF, M.toNat_ofNat]
    rw [toNat_ite01 hC hA, hmod_n]
    rcases even_or_odd_of_isigma0 hI0 n with he | ho
    · have hmod0 : ExpArith.modM n 2 = 0 := (modM_two_eq_zero_iff_isEvenM hI0 n).mpr he
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod0 h), toNat_add_raw hA, M.toNat_ofNat,
        M.toNat_ofNat]
      exact Or.inl ⟨he, rfl⟩
    · have hmod_ne : ExpArith.modM n 2 ≠ 0 := by
        intro h0
        have he := (modM_two_eq_zero_iff_isEvenM hI0 n).mp h0
        rcases odd_cases_of_isigma0 ho with rfl | hod
        · exact isEvenM_ne_one he rfl
        · exact isEvenM_not_isOddGe3M he hod
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod_ne), toNat_ite01 hC hA]
      rcases odd_cases_of_isigma0 ho with rfl | hod
      · have heq1 : M.toNat (M.app (M.app (M.opEqInd hA) (M.ofNat 1)) (M.ofNat 1)) ≠ 0 := by
          rw [ne_eq, toNat_eqInd_eq_zero_raw hA, M.toNat_ofNat]; exact not_not.mpr rfl
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq1), M.toNat_ofNat]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · have hn1 : M.toNat (M.app (M.app (M.opEqInd hA) (M.ofNat n)) (M.ofNat 1)) = 0 := by
          rw [toNat_eqInd_eq_zero_raw hA, M.toNat_ofNat, M.toNat_ofNat]
          exact fun h ↦ isOddGe3M_ne_one hod h
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn1 h), toNat_ite01 hC hA]
        obtain ⟨hcan, hiff_le⟩ := h2_le_of_oddGe3 hod
        by_cases hex : ∃ t ≤ ExpArith.subM n 2, M.evalNat1 g t = 0
        · have hex1 : M.toNat (M.app (M.app (M.opBddEx hC hA) g) nSub2) ≠ 0 := by
            rw [toNat_bddEx_ne_zero_raw hC hA hQF, hnSub2]; exact hex
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hex1), toNat_ite01 hC hA]
          set sOp := M.app (M.app (M.opBddMin hC hA) g) nSub2
          have hs_eq : M.toNat sOp =
              M.toNat (M.app (M.app (M.opBddMin hC hA) g) (M.ofNat (ExpArith.subM n 2))) := by
            simp only [sOp, ← hnSub2, M.ofNat_toNat]
          set s := M.toNat sOp
          have hs_least : IsLeastUnder (fun t ↦ M.evalNat1 g t = 0) n s :=
            hs_eq ▸ hleast_spec g hod hex
          refine Or.inr (Or.inr ⟨hod, Or.inr ⟨s, hs_least, ?_⟩⟩)
          have hmods : M.toNat (M.app (M.opMod2 hC hA) sOp) = ExpArith.modM s 2 := by
            simp only [toNat_mod2_raw hC hA hQF, s]
          rw [hmods]
          by_cases hse : IsEvenM s
          · have hsmod : ExpArith.modM s 2 = 0 := (modM_two_eq_zero_iff_isEvenM hI0 s).mpr hse
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsmod h), toNat_ite01 hC hA]
            by_cases hs3 : s + 3 = n
            · have hs3_nz :
                  M.toNat (M.app (M.app (M.opEqInd hA) (M.app (M.app (M.opAdd hA) sOp)
                    (M.ofNat 3))) (M.ofNat n)) ≠ 0 := by
                rw [ne_eq, toNat_eqInd_eq_zero_raw hA, toNat_add_raw hA]
                simp only [M.toNat_ofNat]; exact not_not.mpr hs3
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs3_nz), hnSub2]
              exact Or.inl ⟨hse, Or.inl ⟨hs3, hcan⟩⟩
            · have hs3_z :
                  M.toNat (M.app (M.app (M.opEqInd hA) (M.app (M.app (M.opAdd hA) sOp)
                    (M.ofNat 3))) (M.ofNat n)) = 0 := by
                rw [toNat_eqInd_eq_zero_raw hA, toNat_add_raw hA]
                simp only [M.toNat_ofNat]; exact hs3
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs3_z h), M.toNat_ofNat]
              exact Or.inl ⟨hse, Or.inr ⟨hs3, rfl⟩⟩
          · have hmod_s : ExpArith.modM s 2 ≠ 0 :=
              mt (modM_two_eq_zero_iff_isEvenM hI0 s).mp hse
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod_s), toNat_ite01 hC hA]
            by_cases hs2 : s + 2 = n
            · have hs2_nz :
                  M.toNat (M.app (M.app (M.opEqInd hA) (M.app (M.app (M.opAdd hA) sOp)
                    (M.ofNat 2))) (M.ofNat n)) ≠ 0 := by
                rw [ne_eq, toNat_eqInd_eq_zero_raw hA, toNat_add_raw hA]
                simp only [M.toNat_ofNat]; exact not_not.mpr hs2
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs2_nz), hnSub2]
              exact Or.inr ⟨hse, Or.inl ⟨hs2, hcan⟩⟩
            · have hs2_z :
                  M.toNat (M.app (M.app (M.opEqInd hA) (M.app (M.app (M.opAdd hA) sOp)
                    (M.ofNat 2))) (M.ofNat n)) = 0 := by
                rw [toNat_eqInd_eq_zero_raw hA, toNat_add_raw hA]
                simp only [M.toNat_ofNat]; exact hs2
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs2_z h), M.toNat_ofNat]
              exact Or.inr ⟨hse, Or.inr ⟨hs2, rfl⟩⟩
        · have hex0 : M.toNat (M.app (M.app (M.opBddEx hC hA) g) nSub2) = 0 := by
            rw [toNat_bddEx_eq_zero_raw hC hA hQF, hnSub2]
            intro t ht hgt; exact hex ⟨t, ht, hgt⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hex0 h), hnSub2]
          exact Or.inr (Or.inr ⟨hod, Or.inl ⟨fun t ht hgt ↦ hex ⟨t, (hiff_le t).mp ht, hgt⟩, hcan⟩⟩)
  have hF₁_eq (g : M.carrier (.base ⇒ .base)) (n : M.natCarrier) :
      M.evalNat1 (M.app F₁Op g) n = b10F1 (fun t ↦ M.evalNat1 g t = 0) n := by
    symm; refine (b10F1_rel_iff hI0 (hQ_least g) n _).mpr ?_
    rw [M.evalNat1_def, CombTerm.compile_lam2]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, CombTerm.eval_v1]
    set nSub2 := M.app (M.app (M.opSub hC hA) (M.ofNat n)) (M.ofNat 2)
    have hnSub2 : M.toNat nSub2 = ExpArith.subM n 2 := by
      simp only [nSub2, toNat_sub_raw hC hA hQF, M.toNat_ofNat]
    have hmod_n : M.toNat (M.app (M.opMod2 hC hA) (M.ofNat n)) = ExpArith.modM n 2 := by
      simp only [toNat_mod2_raw hC hA hQF, M.toNat_ofNat]
    rw [toNat_ite01 hC hA, hmod_n]
    rcases even_or_odd_of_isigma0 hI0 n with he | ho
    · have hmod0 : ExpArith.modM n 2 = 0 := (modM_two_eq_zero_iff_isEvenM hI0 n).mpr he
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod0 h), M.toNat_ofNat]
      exact Or.inl ⟨he, rfl⟩
    · have hmod_ne : ExpArith.modM n 2 ≠ 0 := by
        intro h0
        have he := (modM_two_eq_zero_iff_isEvenM hI0 n).mp h0
        rcases odd_cases_of_isigma0 ho with rfl | hod
        · exact isEvenM_ne_one he rfl
        · exact isEvenM_not_isOddGe3M he hod
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod_ne), toNat_ite01 hC hA]
      rcases odd_cases_of_isigma0 ho with rfl | hod
      · have heq1 : M.toNat (M.app (M.app (M.opEqInd hA) (M.ofNat 1)) (M.ofNat 1)) ≠ 0 := by
          rw [ne_eq, toNat_eqInd_eq_zero_raw hA, M.toNat_ofNat]; exact not_not.mpr rfl
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq1), M.toNat_ofNat]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · have hn1 : M.toNat (M.app (M.app (M.opEqInd hA) (M.ofNat n)) (M.ofNat 1)) = 0 := by
          rw [toNat_eqInd_eq_zero_raw hA, M.toNat_ofNat, M.toNat_ofNat]
          exact fun h ↦ isOddGe3M_ne_one hod h
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn1 h), toNat_ite01 hC hA]
        obtain ⟨_, hiff_le⟩ := h2_le_of_oddGe3 hod
        by_cases hex : ∃ t ≤ ExpArith.subM n 2, M.evalNat1 g t = 0
        · have hex1 : M.toNat (M.app (M.app (M.opBddEx hC hA) g) nSub2) ≠ 0 := by
            rw [toNat_bddEx_ne_zero_raw hC hA hQF, hnSub2]; exact hex
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hex1), toNat_ite01 hC hA]
          set sOp := M.app (M.app (M.opBddMin hC hA) g) nSub2
          have hs_eq : M.toNat sOp =
              M.toNat (M.app (M.app (M.opBddMin hC hA) g) (M.ofNat (ExpArith.subM n 2))) := by
            simp only [sOp, ← hnSub2, M.ofNat_toNat]
          set s := M.toNat sOp
          have hs_least : IsLeastUnder (fun t ↦ M.evalNat1 g t = 0) n s :=
            hs_eq ▸ hleast_spec g hod hex
          refine Or.inr (Or.inr ⟨hod, Or.inr ⟨s, hs_least, ?_⟩⟩)
          have hmods : M.toNat (M.app (M.opMod2 hC hA) sOp) = ExpArith.modM s 2 := by
            simp only [toNat_mod2_raw hC hA hQF, s]
          rw [hmods]
          by_cases hse : IsEvenM s
          · have hsmod : ExpArith.modM s 2 = 0 := (modM_two_eq_zero_iff_isEvenM hI0 s).mpr hse
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsmod h), toNat_add_raw hA, M.toNat_ofNat,
              M.toNat_ofNat]
            exact Or.inl ⟨hse, rfl⟩
          · have hmod_s : ExpArith.modM s 2 ≠ 0 :=
              mt (modM_two_eq_zero_iff_isEvenM hI0 s).mp hse
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod_s), toNat_ite01 hC hA]
            by_cases hs2 : s + 2 = n
            · have hs2_nz :
                  M.toNat (M.app (M.app (M.opEqInd hA) (M.app (M.app (M.opAdd hA) sOp)
                    (M.ofNat 2))) (M.ofNat n)) ≠ 0 := by
                rw [ne_eq, toNat_eqInd_eq_zero_raw hA, toNat_add_raw hA]
                simp only [M.toNat_ofNat]; exact not_not.mpr hs2
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs2_nz), M.toNat_ofNat]
              exact Or.inr ⟨hse, Or.inl ⟨hs2, rfl⟩⟩
            · have hs2_z :
                  M.toNat (M.app (M.app (M.opEqInd hA) (M.app (M.app (M.opAdd hA) sOp)
                    (M.ofNat 2))) (M.ofNat n)) = 0 := by
                rw [toNat_eqInd_eq_zero_raw hA, toNat_add_raw hA]
                simp only [M.toNat_ofNat]; exact hs2
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs2_z h), toNat_add_raw hA, M.toNat_ofNat,
                M.toNat_ofNat]
              exact Or.inr ⟨hse, Or.inr ⟨hs2, rfl⟩⟩
        · have hex0 : M.toNat (M.app (M.app (M.opBddEx hC hA) g) nSub2) = 0 := by
            rw [toNat_bddEx_eq_zero_raw hC hA hQF, hnSub2]
            intro t ht hgt; exact hex ⟨t, ht, hgt⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hex0 h), M.toNat_ofNat]
          exact Or.inr (Or.inr ⟨hod, Or.inl ⟨fun t ht hgt ↦ hex ⟨t, (hiff_le t).mp ht, hgt⟩, rfl⟩⟩)
  let b₀ : M.carrier (.base ⇒ .base) :=
    (CombTerm.lam hC (.app (.app (.val (M.opAdd hA)) .here) (.val (M.ofNat 2)))).compile
  let b₁ : M.carrier (.base ⇒ .base) := M.combI hC .base
  have hb₀_ev (m : M.natCarrier) : M.evalNat1 b₀ m = m + 2 := by
    rw [M.evalNat1_def, CombTerm.compile_lam]; simp
  have hb₁_ev (m : M.natCarrier) : M.evalNat1 b₁ m = m := by
    simp [b₁, M.evalNat1_def, M.app_combI]
  let Rmin : M.carrier ((.base ⇒ .base) ⇒ .base) :=
    (CombTerm.lam hC <|
      .app (.app (.app (.app (.app (.val bB) (.app (.val F₀Op) .here)) (.app (.val F₁Op) .here))
        (.val b₀)) (.val b₁)) (.val (M.ofNat 1))).compile
  refine (modelsLLPO_iff_modelsLLPOmin hRCA).mpr ⟨Rmin, fun g n t _ hgt hmin ↦ ?_⟩
  let Q : M.natCarrier → Prop := fun u ↦ M.evalNat1 g u = 0
  have hf₀_fun : M.evalNat1 (M.app F₀Op g) = b10F0 Q := funext (hF₀_eq g)
  have hf₁_fun : M.evalNat1 (M.app F₁Op g) = b10F1 Q := funext (hF₁_eq g)
  have hf₀_inj : Function.Injective (M.evalNat1 (M.app F₀Op g)) :=
    hf₀_fun ▸ b10F0_injective hI0 (hQ_least g)
  have hf₁_inj : Function.Injective (M.evalNat1 (M.app F₁Op g)) :=
    hf₁_fun ▸ b10F1_injective hI0 (hQ_least g)
  have hb₀_bd : IsRangeBound (M.evalNat1 (M.app F₀Op g)) (M.evalNat1 b₀) := fun m ↦
    ⟨fun ⟨u, hu⟩ ↦ ⟨u, by rw [hb₀_ev, ← hu, hF₀_eq]; exact b10F0_le_add_two hI0 Q u, hu⟩,
     fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩⟩
  have hb₁_bd : IsRangeBound (M.evalNat1 (M.app F₁Op g)) (M.evalNat1 b₁) := fun m ↦
    ⟨fun ⟨u, hu⟩ ↦ ⟨u, by rw [hb₁_ev, ← hu, hF₁_eq]; exact b10F1_le Q u, hu⟩,
     fun ⟨u, _, hu⟩ ↦ ⟨u, hu⟩⟩
  set h := M.app (M.app (M.app (M.app bB (M.app F₀Op g)) (M.app F₁Op g)) b₀) b₁
  obtain ⟨⟨hh_inj, hh_surj⟩, hh_prop⟩ :=
    hbB (M.app F₀Op g) (M.app F₁Op g) b₀ b₁ hf₀_inj hf₁_inj hb₀_bd hb₁_bd
  have hRmin_eq : M.evalApp2 Rmin g = M.evalNat1 h 1 := by
    rw [M.evalApp2_def, CombTerm.compile_lam]; rfl
  let hPairOp : M.carrier (.base ⇒ .base) :=
    (CombTerm.lam hC <|
      .app (.app (.val (M.opMPair hC hA)) (.app (.val (M.opMUnpair1 hC hA)) .here))
        (.app (.val h) (.app (.val (M.opMUnpair2 hC hA)) .here))).compile
  have hhPair_ev (p : M.natCarrier) :
      M.evalNat1 hPairOp p =
        ExpArith.mPair (ExpArith.mUnpair1 p) (M.evalNat1 h (ExpArith.mUnpair2 p)) := by
    rw [M.evalNat1_def, CombTerm.compile_lam]
    simp only [CombTerm.eval_app, CombTerm.eval_val, CombTerm.eval_here, toNat_mPair_raw hC hA hQF,
      toNat_mUnpair1_raw hC hA hQF hI0, M.toNat_ofNat]
    congr 1; rw [← M.ofNat_toNat (M.app (M.opMUnpair2 hC hA) (M.ofNat p)),
      toNat_mUnpair2_raw hC hA hQF hI0, M.toNat_ofNat, ← M.evalNat1_def]
  let f₀Pair (p : M.natCarrier) : M.natCarrier :=
    ExpArith.mPair (ExpArith.mUnpair1 p) (b10F0 Q (ExpArith.mUnpair2 p))
  let f₁Pair (p : M.natCarrier) : M.natCarrier :=
    ExpArith.mPair (ExpArith.mUnpair1 p) (b10F1 Q (ExpArith.mUnpair2 p))
  have hhPair_inj : Function.Injective (M.evalNat1 hPairOp) := fun p₁ p₂ heq ↦ by
    rw [hhPair_ev, hhPair_ev] at heq
    obtain ⟨h1, h2⟩ := ExpArith.mPair_injective hI0 heq
    rw [← ExpArith.mPair_mUnpair hI0 p₁, ← ExpArith.mPair_mUnpair hI0 p₂, h1, hh_inj h2]
  have hhPair_surj : Function.Surjective (M.evalNat1 hPairOp) := fun q ↦ by
    obtain ⟨m, hm⟩ := hh_surj (ExpArith.mUnpair2 q)
    refine ⟨ExpArith.mPair (ExpArith.mUnpair1 q) m, ?_⟩
    rw [hhPair_ev, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0, hm,
      ExpArith.mPair_mUnpair hI0]
  have hhPair_prop (p q : M.natCarrier) (hpq : M.evalNat1 hPairOp p = q) :
      f₀Pair p = q ∨ f₁Pair q = p := by
    rw [hhPair_ev, ← ExpArith.mPair_mUnpair hI0 q] at hpq
    obtain ⟨hq1, hq2⟩ := ExpArith.mPair_injective hI0 hpq
    rcases hh_prop (ExpArith.mUnpair2 p) (ExpArith.mUnpair2 q) hq2 with h0 | h1
    · rw [hF₀_eq] at h0
      exact Or.inl (by change ExpArith.mPair _ _ = _; rw [hq1, h0, ExpArith.mPair_mUnpair hI0])
    · rw [hF₁_eq] at h1
      exact Or.inr (by change ExpArith.mPair _ _ = _; rw [← hq1, h1, ExpArith.mPair_mUnpair hI0])
  have hhPair_mem :
      {r : M.natCarrier | ∃ a, r = ExpArith.mPair a (M.evalNat1 hPairOp a)} ∈ M.omegaModel :=
    isCodedFun_iff.mp (hRCA.isCodedFun_evalNat1 hPairOp)
  obtain ⟨k, r, hkr, hr2⟩ := ExpArith.exists_div_mod_of_isigma0 hI0 (a := t) ExpArith.two_pos
  have hmod_t : ExpArith.modM t 2 = r := (ExpArith.divM_eq_and_modM_eq hkr hr2).2
  rcases ExpArith.eq_zero_or_one_of_lt_two hr2 with rfl | rfl
  · have ht_ev : t = 2 * k := by simpa using hkr
    have hev_eq := b10_even_case hI0 (hQ_least g) (x := 0) (k := k)
      (ht_ev ▸ hgt) (ht_ev ▸ hmin)
      (fun p hp ↦ by dsimp only [f₀Pair]; rw [hp])
      (fun p ↦ ExpArith.mUnpair1_mPair hI0 _ _)
      (fun p hp ↦ by rw [hp])
      hhPair_inj hhPair_prop rfl hhPair_mem
    rw [hhPair_ev, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hev_eq
    have hh1 : M.evalNat1 h 1 = 0 := (ExpArith.mPair_injective hI0 hev_eq).2
    rw [hRmin_eq, hh1, modM_two_of_le_one zero_le, hmod_t]
  · have hod_ne := b10_odd_case hI0 (hQ_least g) (x := 0) (k := k)
      (hkr ▸ hgt) (hkr ▸ hmin)
      (fun p ↦ ExpArith.mUnpair1_mPair hI0 _ _)
      (fun p hp ↦ by rw [hp])
      (fun p hp ↦ by dsimp only [f₁Pair]; rw [hp])
      hhPair_surj hhPair_prop rfl hhPair_mem
    have hh1_ne0 : M.evalNat1 h 1 ≠ 0 := fun hh0 ↦ hod_ne (by
      rw [hhPair_ev, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0, hh0])
    have hb10F0_1 : b10F0 Q 1 = 0 := by
      rcases (b10F0_rel_iff hI0 (hQ_least g) 1 (b10F0 Q 1)).mp rfl with
        ⟨he, _⟩ | ⟨_, hz⟩ | ⟨hod, _⟩
      · exact (isEvenM_ne_one he rfl).elim
      · exact hz
      · exact (isOddGe3M_ne_one hod rfl).elim
    have hb10F1_1 : b10F1 Q 1 = 1 := by
      rcases (b10F1_rel_iff hI0 (hQ_least g) 1 (b10F1 Q 1)).mp rfl with
        ⟨he, _⟩ | ⟨_, hz⟩ | ⟨hod, _⟩
      · exact (isEvenM_ne_one he rfl).elim
      · exact hz
      · exact (isOddGe3M_ne_one hod rfl).elim
    have hh1 : M.evalNat1 h 1 = 1 := by
      rcases hh_prop 1 (M.evalNat1 h 1) rfl with h0 | h1
      · rw [hF₀_eq, hb10F0_1] at h0; exact (hh1_ne0 h0.symm).elim
      · have h1' : b10F1 Q (M.evalNat1 h 1) = b10F1 Q 1 := by
          rw [hF₁_eq] at h1; exact h1.trans hb10F1_1.symm
        exact b10F1_injective hI0 (hQ_least g) h1'
    rw [hRmin_eq, hh1, modM_two_of_le_one le_rfl, hmod_t]

end BoundedBanachImpliesLLPO

section MainEquivalenceAndWitnesses

/-- Over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$, the unbounded Banach principle
$(\mathsf{B}_{\mathbb{N}})$, and the bounded Banach principle $(\mathsf{bB}_{\mathbb{N}})$ are
pairwise equivalent. -/
theorem modelsExists2_tfae_banachNat {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    List.TFAE [M.ModelsExists2, ModelsBanachNat M, ModelsBoundedBanachNat M] := by
  tfae_have 1 → 2 := modelsBanachNat_of_modelsExists2 hRCA
  tfae_have 2 → 3 := fun h ↦ h.modelsBoundedBanachNat hRCA.1
  tfae_have 3 → 1 := fun h ↦
    (modelsExists2_iff_modelsLLPO hRCA).mpr (modelsLLPO_of_modelsBoundedBanachNat hRCA h)
  tfae_finish

/-- Over $\mathsf{RCA}_0^\omega$, $(\exists^2)$ is equivalent to $(\mathsf{B}_{\mathbb{N}})$. -/
theorem modelsExists2_iff_modelsBanachNat {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔ ModelsBanachNat M :=
  (modelsExists2_tfae_banachNat hRCA).out 1 2

/-- Over $\mathsf{RCA}_0^\omega$, $(\exists^2)$ is equivalent to $(\mathsf{bB}_{\mathbb{N}})$. -/
theorem modelsExists2_iff_modelsBoundedBanachNat {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔ ModelsBoundedBanachNat M :=
  (modelsExists2_tfae_banachNat hRCA).out 1 3

/-- Over $\mathsf{RCA}_0^\omega$, $(\mathsf{B}_{\mathbb{N}})$ collapses to
$(\mathsf{bB}_{\mathbb{N}})$. -/
theorem modelsBanachNat_iff_modelsBoundedBanachNat {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    ModelsBanachNat M ↔ ModelsBoundedBanachNat M :=
  (modelsExists2_tfae_banachNat hRCA).out 2 3

/-- Positive witness: `TypeStructure.full` satisfies `ModelsBanachNat`. -/
theorem modelsBanachNat_full : ModelsBanachNat TypeStructure.full :=
  modelsBanachNat_of_modelsExists2 TypeStructure.isRCA0Omega_full TypeStructure.modelsExists2_full

/-- Positive witness: `TypeStructure.full` satisfies `ModelsBoundedBanachNat`. -/
theorem modelsBoundedBanachNat_full : ModelsBoundedBanachNat TypeStructure.full :=
  modelsBanachNat_full.modelsBoundedBanachNat TypeStructure.hasCombinators_full

/-- Positive witness: `TypeStructure.full` satisfies `ModelsBoundingFunctional`. -/
theorem modelsBoundingFunctional_full : ModelsBoundingFunctional TypeStructure.full :=
  modelsBoundingFunctional_of_modelsExists2 TypeStructure.isRCA0Omega_full
    TypeStructure.modelsExists2_full

/-- Negative witness: `TypeStructure.continuous` refutes `ModelsBoundedBanachNat`. -/
theorem not_modelsBoundedBanachNat_continuous : ¬ ModelsBoundedBanachNat TypeStructure.continuous :=
  fun h ↦ TypeStructure.continuous_not_modelsExists2
    ((modelsExists2_iff_modelsBoundedBanachNat TypeStructure.continuous_isRCA0Omega).mpr h)

/-- Negative witness: `TypeStructure.continuous` refutes `ModelsBanachNat`. -/
theorem not_modelsBanachNat_continuous : ¬ ModelsBanachNat TypeStructure.continuous :=
  fun h ↦ not_modelsBoundedBanachNat_continuous
    (h.modelsBoundedBanachNat TypeStructure.continuous_hasCombinators)

end MainEquivalenceAndWitnesses

end Papers.arxiv_2303_05355
