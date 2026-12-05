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

public import Papers.arxiv_2303_05355.CompactBanachReversal

import Mathlib.Data.List.TFAE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Moduli of Uniform Continuity and Parameter-Free Banach Functionals on Compact Spaces

This module formalizes the first half of Section 7 (`\label{sec:moduli}`, Definition 7.1,
Lemma 7.2, and Theorem 7.3) of Jeffry L. Hirst and Carl Mummert, *Banach's theorem in higher order
reverse mathematics* (`main.tex`, `arXiv:2303.05355v1`), over
Kohlenbach's base system $\mathsf{RCA}_0^\omega$:

1. **Modulus-of-uniform-continuity principle $(\mathsf{M})$ (`ModelsModulusM`,
   `modelsModulusM_of_modelsMUC`, `continuous_modelsModulusM`,
   `not_modelsExists2_of_modelsModulusM`)**: Kohlenbach's implication $(\mathsf{MUC}) \to
   (\mathsf{M})$ and separation of $(\mathsf{M})$ from $(\exists^2)$ via `TypeStructure.continuous`
   (refuting the converse of Lemma 7.2).
2. **Lemma 7.2 (`\label{7B1}`, `modelsModulusM_of_modelsExists2`)**: over
   $\mathsf{RCA}_0^\omega + (\exists^2)$, every compact coded complete separable metric space $X$
   and coded complete separable metric space $Y$ admit a functional $M$ mapping each continuous
   $f : X \to Y$ to a modulus of uniform continuity $M(f)$.
3. **Repaired Theorem 7.3 (`\label{7C1}`, `IsContBanachCompactFunctional`,
   `ModelsContBanachCompact`, `modelsExists2_iff_forall_compact_contBanachCompact`,
   `modelsExists2_tfae_contBanachCompact`)**: over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$
   is equivalent to the existence on every compact coded complete separable metric space $X$ of a
   parameter-free Banach functional $B'_X(f, g)$ mapping each pair of **continuous** injections
   $f, g : X \to X$ to a Banach bijection.
The genuine-model disproof of the literal unguarded statement of Theorem 7.3 on
`TypeStructure.arith` (`not_unguarded_thm73`) is formalized in the companion module
`Papers.arxiv_2303_05355.UnguardedBanachCounterexample`.

## Main declarations

- `modelsModulusM_of_modelsMUC`, `continuous_modelsModulusM`,
  `not_modelsExists2_of_modelsModulusM`.
- `modelsModulusM_of_modelsExists2`: Lemma 7.2.
- `IsContBanachCompactFunctional`, `ModelsContBanachCompact`,
  `modelsContBanachCompact_of_modelsExists2`, `modelsBanachCompact_of_modelsContBanachCompact`,
  `modelsExists2_iff_forall_compact_contBanachCompact`, `modelsExists2_tfae_contBanachCompact`:
  repaired Theorem 7.3.

## Source correspondence

- `main.tex` (`arXiv:2303.05355v1`, Section 7, lines 1471–1579):
  - Definition of $(\mathsf{M})$ and $(\mathsf{MUC}) \to (\mathsf{M})$ (lines 1475–1486,
    1577–1578): `TypeStructure.ModelsModulusM`, `modelsModulusM_of_modelsMUC`,
    `not_modelsExists2_of_modelsModulusM`.
  - `Lemma \ref{7B1}` (lines 1488–1558): `modelsModulusM_of_modelsExists2`.
  - `Theorem \ref{7C1}` (lines 1562–1575): `modelsExists2_iff_forall_compact_contBanachCompact`,
    `modelsExists2_tfae_contBanachCompact` (see `UnguardedBanachCounterexample` for the disproof of
    the unguarded variant).

## Formalization Notes

In `Theorem \ref{7C1}` (`main.tex` lines 1562–1566), the authors state that $(\exists^2)$ is
equivalent over $\mathsf{RCA}_0^\omega$ to the existence on every compact complete separable metric
space $X$ of a functional $B'_X$ mapping "each pair of injections from $X$ to $X$" to a Banach
bijection, inadvertently omitting the hypothesis that $f$ and $g$ are continuous; their proof on
lines 1569–1572 explicitly invokes Lemma 7.2 to compute moduli $M(f)$ and $M(g)$,
which applies only when $f$ and $g$ are continuous. Over $\mathsf{RCA}_0^\omega$ (whose recursion
axiom is type-$0$ `natRec0`), the literal unguarded claim is false: `TypeStructure.arith` satisfies
`IsRCA0Omega` and `ModelsExists2`, yet `exists_arith_cantor_inj_without_banachBij` exhibits two
discontinuous injections on $2^{\mathbb{N}}$ with no Banach bijection in `TypeStructure.arith`. See
`README.md#formalization-notes`.
-/

@[expose] public section

open scoped SimpleType

namespace Papers.arxiv_2303_05355

open TypeStructure
open TypeStructure.CombTerm (lam compile_lam compile_lam2 compile_lam3 eval_lam eval_app eval_val
  eval_here eval_v1 eval_v2 eval_v3 eval_v4 v1 v2 v3 v4)
open ExpArith (mPair mUnpair1 mUnpair2 mUnpair1_mPair mUnpair2_mPair subM add_one_le_iff)

/-! ### 1. Principle $(\mathsf{M})$, $(\mathsf{MUC}) \to (\mathsf{M})$, and Separation -/

section Helpers

private theorem compile_lam4 {M : TypeStructure} (hC : M.HasCombinators)
    {σ₀ σ₁ σ₂ σ₃ τ : SimpleType} (t : CombTerm M [σ₃, σ₂, σ₁, σ₀] τ)
    (a : M.carrier σ₀) (b : M.carrier σ₁) (c : M.carrier σ₂) (d : M.carrier σ₃) :
    M.app (M.app (M.app (M.app ((((t.lam hC).lam hC).lam hC).lam hC).compile a) b) c) d =
      t.eval (d, c, b, a, PUnit.unit) := by
  rw [compile_lam3, eval_lam]

private theorem eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (one_le_of_ne_zero (ne_of_gt hpos))) hne

private theorem eq_one_of_le_one_of_ne_zero {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 0) : a = 1 :=
  le_antisymm ha (one_le_of_ne_zero hne)

private theorem app_base_b {M : TypeStructure} (f : M.carrier (.base ⇒ .base))
    (x : M.carrier .base) : M.app f x = M.ofNat (M.evalNat1 f (M.toNat x)) := by
  rw [M.evalNat1_def, M.ofNat_toNat, M.ofNat_toNat]

private theorem bool_app_eq_ite {M : TypeStructure} (x : M.carrier .base) (P : Prop) [Decidable P]
    (hle : M.toNat x ≤ 1) (h1 : M.toNat x = 1 ↔ P) : x = M.ofNat (if P then 1 else 0) :=
  ofNat_toNat_eq _ _ <| by
    split_ifs with h <;> [exact h1.mpr h; exact eq_zero_of_le_one_of_ne_one hle (mt h1.mp h)]

private theorem app_opLeInd_b {M : TypeStructure} (hA : M.HasArithOps) (x y : M.carrier .base)
    [Decidable (M.toNat x ≤ M.toNat y)] :
    M.app (M.app (opLeInd hA) x) y = M.ofNat (if M.toNat x ≤ M.toNat y then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x, ← M.ofNat_toNat y]
  exact bool_app_eq_ite _ _ (eval_opLeInd_le hA _ _) (eval_opLeInd_eq_one_iff hA _ _)

private theorem app_opNot01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (x : M.carrier .base) [Decidable (M.toNat x = 0)] :
    M.app (opNot01 hC hA) x = M.ofNat (if M.toNat x = 0 then 1 else 0) := by
  conv_lhs => rw [← M.ofNat_toNat x]
  exact bool_app_eq_ite _ _ (evalNat1_opNot01_le hC hA _) (evalNat1_opNot01_eq_one_iff hC hA _)

private theorem app_opIte01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (c a b : M.carrier .base) [Decidable (M.toNat c = 0)] :
    M.app (M.app (M.app (opIte01 hC hA) c) a) b =
      M.ofNat (if M.toNat c = 0 then M.toNat b else M.toNat a) := by
  conv_lhs => rw [← M.ofNat_toNat c, ← M.ofNat_toNat a, ← M.ofNat_toNat b]
  split_ifs with hc <;> [rw [hc, app_opIte01_zero]; exact app_opIte01_of_ne_zero hC hA hc _ _]

/-- Boolean indicator in `M` for `Y.DistGtPow2 u v m`, constructed from a Kleene $(\exists^2)$
functional `E`. -/
noncomputable def opDistGtPow2Bool {M : TypeStructure} (Y : CodedCSMS M)
    (hC : M.HasCombinators) (hA : M.HasArithOps) (E : M.carrier ((.base ⇒ .base) ⇒ .base)) :
    M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base) :=
  (lam hC <| lam hC <| lam hC <| .app (.val (opNot01 hC hA))
    (.app (.val E) (.app (.app (.app (.val (Y.opDistGtPow2Wit hC hA)) v2) v1) .here))).compile

theorem opDistGtPow2Bool_spec {M : TypeStructure} (Y : CodedCSMS M)
    (hC : M.HasCombinators) (hA : M.HasArithOps) {E : M.carrier ((.base ⇒ .base) ⇒ .base)}
    (hE : M.IsKleeneExists2On E) (u v : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (opDistGtPow2Bool Y hC hA E) u) v) (M.ofNat m)) ≤ 1 ∧
      (M.toNat (M.app (M.app (M.app (opDistGtPow2Bool Y hC hA E) u) v) (M.ofNat m)) = 1 ↔
        Y.DistGtPow2 u v m) := by
  let wSeq := M.app (M.app (M.app (Y.opDistGtPow2Wit hC hA) u) v) (M.ofNat m)
  have hev : M.toNat (M.app (M.app (M.app (opDistGtPow2Bool Y hC hA E) u) v) (M.ofNat m)) =
      M.evalNat1 (opNot01 hC hA) (M.evalApp2 E wSeq) := by
    simp only [opDistGtPow2Bool, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2]
    rw [← M.ofNat_toNat (M.app E wSeq), ← M.evalNat1_def, ← M.evalApp2_def]
  rw [hev]
  refine ⟨evalNat1_opNot01_le hC hA _, (evalNat1_opNot01_eq_one_iff hC hA _).trans ?_⟩
  rw [hE.2 wSeq, Y.distGtPow2_iff]
  exact exists_congr fun k ↦ Y.evalNat1_opDistGtPow2Wit_eq_zero_iff hC hA u v m k

end Helpers

/-- Kohlenbach's implication $(\mathsf{MUC}) \to (\mathsf{M})$ over $\mathsf{RCA}_0^\omega$
(`main.tex` Section 7, lines 1481–1484). -/
theorem modelsModulusM_of_modelsMUC {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hMUC : M.ModelsMUC) : M.ModelsModulusM :=
  PaperLib.TypeStructure.IsRCA0Omega.modelsModulusM_of_modelsMUC hRCA hMUC

/-- The continuous-functional model `TypeStructure.continuous` satisfies $(\mathsf{M})$. -/
theorem continuous_modelsModulusM : TypeStructure.continuous.ModelsModulusM :=
  PaperLib.TypeStructure.IsRCA0Omega.modelsModulusM_of_modelsMUC
    TypeStructure.continuous_isRCA0Omega TypeStructure.continuous_modelsMUC

/-- Failure of the converse of Lemma 7.2 (`main.tex` lines 1577–1578): $(\mathsf{M})$ does not
imply $(\exists^2)$ over $\mathsf{RCA}_0^\omega$, witnessed by `TypeStructure.continuous`. -/
theorem not_modelsExists2_of_modelsModulusM :
    ¬ (∀ M : TypeStructure, M.IsRCA0Omega → M.ModelsModulusM → M.ModelsExists2) :=
  fun h ↦ TypeStructure.continuous_not_modelsExists2
    (h TypeStructure.continuous TypeStructure.continuous_isRCA0Omega continuous_modelsModulusM)

/-! ### 2. Lemma 7.2: $(\exists^2) \to (\mathsf{M})$ over $\mathsf{RCA}_0^\omega$ -/

section Lemma72

private def NetModulusProp {M : TypeStructure} (X Y : CodedCSMS M)
    (lenSeq : M.carrier (.base ⇒ .base)) (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base))
    (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) (m n : M.natCarrier) : Prop :=
  ∀ j i : M.natCarrier, i ≤ M.evalNat1 lenSeq j →
    ∀ j' i' : M.natCarrier, i' ≤ M.evalNat1 lenSeq j' →
      let xij := M.app (M.app ptNet (M.ofNat i)) (M.ofNat j)
      let xi'j' := M.app (M.app ptNet (M.ofNat i')) (M.ofNat j')
      X.DistLtPow2 xij xi'j' n → Y.DistLePow2 (M.app f xij) (M.app f xi'j') (m + 2)

/-- **Lemma 7.2**: over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ implies the
modulus-of-uniform-continuity principle $(\mathsf{M})$. -/
theorem modelsModulusM_of_modelsExists2 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hEx : M.ModelsExists2) : M.ModelsModulusM := by
  classical
  rw [modelsModulusM_iff]
  intro X Y hCmp
  let hC := hRCA.1
  let hA := hRCA.2.1
  have hQF := hRCA.2.2.1
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  obtain ⟨E, hE⟩ := hEx
  have hEx' : M.ModelsExists2 := ⟨E, hE⟩
  obtain ⟨μ, hμ⟩ := (modelsExists2_iff_modelsMu hRCA).mp hEx'
  obtain ⟨lenSeq, ptNet, hWit⟩ := (X.isCompact_iff).mp hCmp
  have hWit' := (X.isCompactWitness_iff).mp hWit
  let dLt := opDistLtPow2Bool X hC hA E
  let dGt := opDistGtPow2Bool Y hC hA E
  -- `aOp f m n t = 0` iff `t` codes `(i, j, i', j')` violating `NetModulusProp` at `(m, n)`
  let aOp : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ .base ⇒ .base ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <| lam hC <| lam hC <|
      let p₁ := .app (.val (opMUnpair1 hC hA)) .here
      let p₂ := .app (.val (opMUnpair2 hC hA)) .here
      let i₁ := .app (.val (opMUnpair1 hC hA)) p₁
      let j₁ := .app (.val (opMUnpair2 hC hA)) p₁
      let i₂ := .app (.val (opMUnpair1 hC hA)) p₂
      let j₂ := .app (.val (opMUnpair2 hC hA)) p₂
      let x₁ := .app (.app (.val ptNet) i₁) j₁
      let x₂ := .app (.app (.val ptNet) i₂) j₂
      let bnd := .app (.app (.val (opAnd01 hC hA))
        (.app (.app (.val (opLeInd hA)) i₁) (.app (.val lenSeq) j₁)))
        (.app (.app (.val (opLeInd hA)) i₂) (.app (.val lenSeq) j₂))
      let near := .app (.app (.app (.val dLt) x₁) x₂) v1
      let far := .app (.app (.app (.val dGt) (.app v3 x₁)) (.app v3 x₂))
        (.app (.app (.val (opAdd hA)) v2) (.val (M.ofNat 2)))
      .app (.val (opNot01 hC hA))
        (.app (.app (.val (opAnd01 hC hA)) bnd)
          (.app (.app (.val (opAnd01 hC hA)) near) far))).compile
  have haOp_spec (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) (m n t : M.natCarrier) :
      let i₁ := mUnpair1 (mUnpair1 t)
      let j₁ := mUnpair2 (mUnpair1 t)
      let i₂ := mUnpair1 (mUnpair2 t)
      let j₂ := mUnpair2 (mUnpair2 t)
      let x₁ := M.app (M.app ptNet (M.ofNat i₁)) (M.ofNat j₁)
      let x₂ := M.app (M.app ptNet (M.ofNat i₂)) (M.ofNat j₂)
      M.evalNat1 (M.app (M.app (M.app aOp f) (M.ofNat m)) (M.ofNat n)) t = 0 ↔
        (i₁ ≤ M.evalNat1 lenSeq j₁ ∧ i₂ ≤ M.evalNat1 lenSeq j₂) ∧
        X.DistLtPow2 x₁ x₂ n ∧ Y.DistGtPow2 (M.app f x₁) (M.app f x₂) (m + 2) := by
    intro i₁ j₁ i₂ j₂ x₁ x₂
    conv_lhs => rw [M.evalNat1_def]
    simp only [aOp, compile_lam4, eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3,
      app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0,
      app_base_b lenSeq, app_opLeInd_b, app_opAdd, M.toNat_ofNat]
    set bndVal := M.toNat (M.app (M.app (opAnd01 hC hA)
      (M.ofNat (if i₁ ≤ M.evalNat1 lenSeq j₁ then 1 else 0)))
      (M.ofNat (if i₂ ≤ M.evalNat1 lenSeq j₂ then 1 else 0)))
    set nearVal := M.toNat (M.app (M.app (M.app dLt x₁) x₂) (M.ofNat n))
    set farVal := M.toNat (M.app (M.app (M.app dGt (M.app f x₁)) (M.app f x₂)) (M.ofNat (m + 2)))
    set nfVal := M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat nearVal)) (M.ofNat farVal))
    set totVal := M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat bndVal)) (M.ofNat nfVal))
    change M.toNat (M.app (opNot01 hC hA)
      (M.app (M.app (opAnd01 hC hA)
        (M.app (M.app (opAnd01 hC hA)
          (M.ofNat (if i₁ ≤ M.evalNat1 lenSeq j₁ then 1 else 0)))
          (M.ofNat (if i₂ ≤ M.evalNat1 lenSeq j₂ then 1 else 0))))
        (M.app (M.app (opAnd01 hC hA)
          (M.app (M.app (M.app dLt x₁) x₂) (M.ofNat n)))
          (M.app (M.app (M.app dGt (M.app f x₁)) (M.app f x₂)) (M.ofNat (m + 2)))))) = 0 ↔ _
    rw [show M.app (M.app (opAnd01 hC hA)
          (M.ofNat (if i₁ ≤ M.evalNat1 lenSeq j₁ then 1 else 0)))
          (M.ofNat (if i₂ ≤ M.evalNat1 lenSeq j₂ then 1 else 0)) = M.ofNat bndVal from
          (M.ofNat_toNat _).symm,
      show M.app (M.app (M.app dLt x₁) x₂) (M.ofNat n) = M.ofNat nearVal from
        (M.ofNat_toNat _).symm,
      show M.app (M.app (M.app dGt (M.app f x₁)) (M.app f x₂)) (M.ofNat (m + 2)) =
        M.ofNat farVal from (M.ofNat_toNat _).symm,
      show M.app (M.app (opAnd01 hC hA) (M.ofNat nearVal)) (M.ofNat farVal) = M.ofNat nfVal from
        (M.ofNat_toNat _).symm,
      show M.app (M.app (opAnd01 hC hA) (M.ofNat bndVal)) (M.ofNat nfVal) = M.ofNat totVal from
        (M.ofNat_toNat _).symm,
      ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
    have htot_ne : totVal ≠ 0 ↔ totVal = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
    have hbnd_ne : bndVal ≠ 0 ↔ bndVal = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
    have hnf_ne : nfVal ≠ 0 ↔ nfVal = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
    have hnear_sp := opDistLtPow2Bool_spec X hC hA hE x₁ x₂ n
    have hfar_sp := opDistGtPow2Bool_spec Y hC hA hE (M.app f x₁) (M.app f x₂) (m + 2)
    have hnear_ne : nearVal ≠ 0 ↔ nearVal = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero hnear_sp.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
    have hfar_ne : farVal ≠ 0 ↔ farVal = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero hfar_sp.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
    rw [htot_ne, toNat_app_opAnd01_eq_one_iff, hbnd_ne, toNat_app_opAnd01_eq_one_iff,
      hnf_ne, toNat_app_opAnd01_eq_one_iff, hnear_ne, hnear_sp.2, hfar_ne, hfar_sp.2]
    refine and_congr (and_congr ?_ ?_) Iff.rfl
    · split_ifs with h1 <;> simp [h1]
    · split_ifs with h2 <;> simp [h2]
  -- `notBOp f m n = opNot01 (E (aOp f m n))` equals `0` iff `NetModulusProp X Y lenSeq ptNet f m n`
  let notBOp : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ .base ⇒ .base ⇒ .base) :=
    (lam hC <| lam hC <| lam hC <| .app (.val (opNot01 hC hA))
      (.app (.val E) (.app (.app (.app (.val aOp) v2) v1) .here))).compile
  have hnotB_iff (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) (m n : M.natCarrier) :
      M.evalNat1 (M.app (M.app notBOp f) (M.ofNat m)) n = 0 ↔
        NetModulusProp X Y lenSeq ptNet f m n := by
    let seqT := M.app (M.app (M.app aOp f) (M.ofNat m)) (M.ofNat n)
    conv_lhs => rw [M.evalNat1_def]
    simp only [notBOp, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2]
    rw [← M.ofNat_toNat (M.app E seqT), ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff,
      ← M.evalApp2_def, ← not_iff_not, not_not, hE.2 seqT]
    dsimp only [NetModulusProp]; push Not
    constructor
    · rintro ⟨t, ht0⟩
      obtain ⟨⟨hi₁, hi₂⟩, hnear, hfar⟩ := (haOp_spec f m n t).mp ht0
      exact ⟨mUnpair2 (mUnpair1 t), mUnpair1 (mUnpair1 t), hi₁,
        mUnpair2 (mUnpair2 t), mUnpair1 (mUnpair2 t), hi₂, hnear,
        fun hle ↦ (Y.distLePow2_iff).mp hle hfar⟩
    · rintro ⟨j₁, i₁, hi₁, j₂, i₂, hi₂, hnear, hnotLe⟩
      have hfar : Y.DistGtPow2 (M.app f (M.app (M.app ptNet (M.ofNat i₁)) (M.ofNat j₁)))
          (M.app f (M.app (M.app ptNet (M.ofNat i₂)) (M.ofNat j₂))) (m + 2) := by
        by_contra hng; exact hnotLe ((Y.distLePow2_iff).mpr hng)
      refine ⟨mPair (mPair i₁ j₁) (mPair i₂ j₂), (haOp_spec f m n _).mpr ?_⟩
      simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0]
      exact ⟨⟨hi₁, hi₂⟩, hnear, hfar⟩
  -- `Φ f m = μ (notBOp f m) + 2`
  let Φ : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| .app (.app (.val (opAdd hA))
      (.app (.val μ) (.app (.app (.val notBOp) v1) .here))) (.val (M.ofNat 2))).compile
  have hΦ_ev (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) (m : M.natCarrier) :
      M.evalNat1 (M.app Φ f) m = M.evalApp2 μ (M.app (M.app notBOp f) (M.ofNat m)) + 2 := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [Φ, M.evalApp2_def, compile_lam2, eval_app, eval_val, eval_here, eval_v1]
    rw [← M.ofNat_toNat (M.app μ _), app_opAdd, M.toNat_ofNat, M.toNat_ofNat]
  refine ⟨Φ, fun f hf ↦ ?_⟩
  obtain ⟨hMP_f, hCont_f⟩ := (X.isCont_iff Y).mp hf
  have hMapF := (X.mapsPoints_iff Y).mp hMP_f
  obtain ⟨_, _, hSC_f⟩ := (X.isSeqCont_iff Y).mp hf.isSeqCont
  -- Step 1: for continuous `f` and every `m`, some `n` satisfies `NetModulusProp`
  have hex_net (m : M.natCarrier) : ∃ n : M.natCarrier, NetModulusProp X Y lenSeq ptNet f m n := by
    by_contra hnone; push Not at hnone
    have hex_t (n : M.natCarrier) : ∃ t : M.natCarrier,
        M.evalNat1 (M.app (M.app (M.app aOp f) (M.ofNat m)) (M.ofNat n)) t = 0 := by
      by_contra hno_t; push Not at hno_t
      apply hnone n
      rw [← hnotB_iff]
      conv_lhs => rw [M.evalNat1_def]
      simp only [notBOp, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2]
      have hE1 : M.evalApp2 E (M.app (M.app (M.app aOp f) (M.ofNat m)) (M.ofNat n)) = 1 :=
        eq_one_of_le_one_of_ne_zero (hE.1 _) (mt (hE.2 _).mp (not_exists.mpr hno_t))
      rw [← M.ofNat_toNat (M.app E _), ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff,
        ← M.evalApp2_def, hE1]
      exact one_ne_zero
    let tSeq : M.carrier (.base ⇒ .base) :=
      (lam hC <| .app (.val μ) (.app (.app (.app (.val aOp) (.val f)) (.val (M.ofNat m)))
        .here)).compile
    have htSeq_spec (n : M.natCarrier) :
        let t := M.evalNat1 tSeq n
        (mUnpair1 (mUnpair1 t) ≤ M.evalNat1 lenSeq (mUnpair2 (mUnpair1 t)) ∧
          mUnpair1 (mUnpair2 t) ≤ M.evalNat1 lenSeq (mUnpair2 (mUnpair2 t))) ∧
        X.DistLtPow2 (M.app (M.app ptNet (M.ofNat (mUnpair1 (mUnpair1 t))))
          (M.ofNat (mUnpair2 (mUnpair1 t))))
          (M.app (M.app ptNet (M.ofNat (mUnpair1 (mUnpair2 t))))
            (M.ofNat (mUnpair2 (mUnpair2 t)))) n ∧
        Y.DistGtPow2 (M.app f (M.app (M.app ptNet (M.ofNat (mUnpair1 (mUnpair1 t))))
          (M.ofNat (mUnpair2 (mUnpair1 t)))))
          (M.app f (M.app (M.app ptNet (M.ofNat (mUnpair1 (mUnpair2 t))))
            (M.ofNat (mUnpair2 (mUnpair2 t))))) (m + 2) := by
      have ht_ev : M.evalNat1 tSeq n =
          M.evalApp2 μ (M.app (M.app (M.app aOp f) (M.ofNat m)) (M.ofNat n)) := by
        simp only [tSeq, M.evalNat1_def, M.evalApp2_def, compile_lam, eval_app, eval_val, eval_here]
      exact (haOp_spec f m n (M.evalNat1 tSeq n)).mp (ht_ev ▸ (hμ _ (hex_t n)).1)
    let P : M.carrier (.base ⇒ .base ⇒ .base) :=
      (lam hC <|
        let p₁ := .app (.val (opMUnpair1 hC hA)) (.app (.val tSeq) .here)
        .app (.app (.val ptNet) (.app (.val (opMUnpair1 hC hA)) p₁))
          (.app (.val (opMUnpair2 hC hA)) p₁)).compile
    let Q : M.carrier (.base ⇒ .base ⇒ .base) :=
      (lam hC <|
        let p₂ := .app (.val (opMUnpair2 hC hA)) (.app (.val tSeq) .here)
        .app (.app (.val ptNet) (.app (.val (opMUnpair1 hC hA)) p₂))
          (.app (.val (opMUnpair2 hC hA)) p₂)).compile
    have hP_app (n : M.natCarrier) : M.app P (M.ofNat n) =
        M.app (M.app ptNet (M.ofNat (mUnpair1 (mUnpair1 (M.evalNat1 tSeq n)))))
          (M.ofNat (mUnpair2 (mUnpair1 (M.evalNat1 tSeq n)))) := by
      simp only [P, compile_lam, eval_app, eval_val, eval_here, app_base_b tSeq,
        app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0, M.toNat_ofNat]
    have hQ_app (n : M.natCarrier) : M.app Q (M.ofNat n) =
        M.app (M.app ptNet (M.ofNat (mUnpair1 (mUnpair2 (M.evalNat1 tSeq n)))))
          (M.ofNat (mUnpair2 (mUnpair2 (M.evalNat1 tSeq n)))) := by
      simp only [Q, compile_lam, eval_app, eval_val, eval_here, app_base_b tSeq,
        app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0, M.toNat_ofNat]
    have hP_pt (n : M.natCarrier) : X.IsPoint (M.app P (M.ofNat n)) := by
      rw [hP_app]; exact hWit'.1 _ _ (htSeq_spec n).1.1
    have hQ_pt (n : M.natCarrier) : X.IsPoint (M.app Q (M.ofNat n)) := by
      rw [hQ_app]; exact hWit'.1 _ _ (htSeq_spec n).1.2
    obtain ⟨π, P', z, hmono, hP'_eq, hz, hTP⟩ :=
      PaperLib.TypeStructure.CodedCSMS.exists_tendstoMetric_subseq_of_isCompact
        hRCA hEx' hCmp hP_pt
    let Q' : M.carrier (.base ⇒ .base ⇒ .base) :=
      M.app (M.app (combB hC .base .base (.base ⇒ .base)) Q) π
    have hQ'_eq (l : M.natCarrier) :
        M.app Q' (M.ofNat l) = M.app Q (M.ofNat (M.evalNat1 π l)) := by
      simp only [Q', app_combB, app_base_b π, M.toNat_ofNat]
    have hQ'_pt (l : M.natCarrier) : X.IsPoint (M.app Q' (M.ofNat l)) := by
      rw [hQ'_eq]; exact hQ_pt _
    have hTQ : X.TendstoMetric Q' z := by
      rw [X.tendstoMetric_iff]; intro r
      obtain ⟨N, hN⟩ := (X.tendstoMetric_iff).mp hTP (r + 1)
      refine ⟨max N (r + 1), fun l hl ↦ ?_⟩
      have hl_π : r + 1 ≤ M.evalNat1 π l :=
        le_trans (le_max_right N (r + 1)) (le_trans hl (id_le_of_strictMono hRCA hmono l))
      have hd_QP : X.DistLtPow2 (M.app Q' (M.ofNat l)) (M.app P' (M.ofNat l)) (r + 1) := by
        rw [hQ'_eq, hP'_eq]
        refine X.distLtPow2_symm (hP_pt _) (hQ_pt _) (X.distLtPow2_mono hl_π ?_)
        rw [hP_app, hQ_app]
        exact (htSeq_spec (M.evalNat1 π l)).2.1
      exact X.distLtPow2_triangle (hQ'_pt l) (hP'_eq l ▸ hP_pt _) hz hd_QP
        (hN l (le_trans (le_max_left N (r + 1)) hl))
    obtain ⟨N₁, hN₁⟩ := hSC_f P' z (fun l ↦ hP'_eq l ▸ hP_pt _) hz hTP (m + 3)
    obtain ⟨N₂, hN₂⟩ := hSC_f Q' z hQ'_pt hz hTQ (m + 3)
    set l := max N₁ N₂
    have hm23 : (m + 2) + 1 = m + 3 := by ring
    have hd_lt : Y.DistLtPow2 (M.app f (M.app P' (M.ofNat l)))
        (M.app f (M.app Q' (M.ofNat l))) (m + 2) :=
      Y.distLtPow2_triangle (hMapF _ (hP'_eq l ▸ hP_pt _)) (hMapF z hz) (hMapF _ (hQ'_pt l))
        (hm23.symm ▸ hN₁ l (le_max_left _ _))
        (Y.distLtPow2_symm (hMapF _ (hQ'_pt l)) (hMapF z hz)
          (hm23.symm ▸ hN₂ l (le_max_right _ _)))
    rw [hP'_eq, hQ'_eq] at hd_lt
    refine Y.not_distLtPow2_and_distGtPow2 (hMapF _ (hP_pt _)) (hMapF _ (hQ_pt _)) (m + 2)
      ⟨hd_lt, ?_⟩
    rw [hP_app, hQ_app]
    exact (htSeq_spec (M.evalNat1 π l)).2.2
  -- Step 2: verify `X.IsModulusUniformCont Y f (M.app Φ f)`
  refine (X.isModulusUniformCont_iff Y).mpr fun m u v hu hv huv ↦ ?_
  set n := M.evalApp2 μ (M.app (M.app notBOp f) (M.ofNat m))
  rw [hΦ_ev] at huv
  obtain ⟨n₀, hn₀⟩ := hex_net m
  have hn_prop : NetModulusProp X Y lenSeq ptNet f m n :=
    (hnotB_iff f m n).mp (hμ _ ⟨n₀, (hnotB_iff f m n₀).mpr hn₀⟩).1
  obtain ⟨δu, hδu⟩ := hCont_f u hu (m + 4)
  obtain ⟨δv, hδv⟩ := hCont_f v hv (m + 4)
  set J := max (max δu δv) (n + 2)
  obtain ⟨i₁, hi₁_le, hi₁_d⟩ := hWit'.2 u hu J
  obtain ⟨i₂, hi₂_le, hi₂_d⟩ := hWit'.2 v hv J
  set x₁ := M.app (M.app ptNet (M.ofNat i₁)) (M.ofNat J)
  set x₂ := M.app (M.app ptNet (M.ofNat i₂)) (M.ofNat J)
  have hx₁_pt : X.IsPoint x₁ := hWit'.1 J i₁ hi₁_le
  have hx₂_pt : X.IsPoint x₂ := hWit'.1 J i₂ hi₂_le
  have hJn2 : n + 2 ≤ J := le_max_right (max δu δv) (n + 2)
  have hn12 : (n + 1) + 1 = n + 2 := by ring
  have hx₁_v : X.DistLtPow2 x₁ v (n + 1) :=
    X.distLtPow2_triangle hx₁_pt hu hv
      (hn12.symm ▸ X.distLtPow2_mono hJn2 hi₁_d) (hn12.symm ▸ huv)
  have hx₁_x₂ : X.DistLtPow2 x₁ x₂ n :=
    X.distLtPow2_triangle hx₁_pt hv hx₂_pt hx₁_v
      (X.distLtPow2_symm hx₂_pt hv
        (X.distLtPow2_mono (le_trans (by rw [show n + 2 = (n + 1) + 1 by ring]; exact le_self_add)
          hJn2) hi₂_d))
  have hfx₁_fx₂ : Y.DistLePow2 (M.app f x₁) (M.app f x₂) ((m + 1) + 1) := by
    rw [show (m + 1) + 1 = m + 2 by ring]
    exact hn_prop J i₁ hi₁_le J i₂ hi₂_le hx₁_x₂
  have hfu_fx₁ : Y.DistLtPow2 (M.app f u) (M.app f x₁) (m + 4) :=
    hδu x₁ hx₁_pt (X.distLtPow2_symm hx₁_pt hu
      (X.distLtPow2_mono (le_trans (le_max_left δu δv) (le_max_left _ _)) hi₁_d))
  have hfx₂_fv : Y.DistLtPow2 (M.app f x₂) (M.app f v) ((m + 1) + 3) := by
    rw [show (m + 1) + 3 = m + 4 by ring]
    exact Y.distLtPow2_symm (hMapF v hv) (hMapF x₂ hx₂_pt)
      (hδv x₂ hx₂_pt (X.distLtPow2_symm hx₂_pt hv
        (X.distLtPow2_mono (le_trans (le_max_right δu δv) (le_max_left _ _)) hi₂_d)))
  have hfx₁_fv : Y.DistLtPow2 (M.app f x₁) (M.app f v) (m + 1) :=
    Y.distLtPow2_of_distLePow2_succ_of_distLtPow2_add_three
      (hMapF x₁ hx₁_pt) (hMapF x₂ hx₂_pt) (hMapF v hv) hfx₁_fx₂ hfx₂_fv
  exact Y.distLtPow2_triangle (hMapF u hu) (hMapF x₁ hx₁_pt) (hMapF v hv)
    (Y.distLtPow2_mono (by rw [show m + 4 = (m + 1) + 3 by ring]; exact le_self_add) hfu_fx₁)
    hfx₁_fv

end Lemma72

/-! ### 3. Repaired Theorem 7.3: Parameter-Free Banach Functionals -/

/-- Specification of a parameter-free Banach functional $B'_X$ on continuous injections of a coded
complete separable metric space $X$ (the repaired statement of `main.tex` Theorem 7.3 /
`\label{7C1}`): for each pair of continuous injections $f, g : X \to X$, $H = B'_X(f, g)$ is a
bijection $X \to X$ satisfying $H(x) =_X f(x)$ or $g(H(x)) =_X x$ for all $x \in X$. -/
def IsContBanachCompactFunctional {M : TypeStructure} (X : CodedCSMS M)
    (B' : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      ((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  ∀ f g : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)),
    X.IsCont X f → X.IsCont X g → X.IsInj X f → X.IsInj X g →
    let H := M.app (M.app B' f) g
    X.IsBij X H ∧
    ∀ x : M.carrier (.base ⇒ .base), X.IsPoint x →
      X.PointEq (M.app H x) (M.app f x) ∨ X.PointEq (M.app g (M.app H x)) x

/-- Principle $(\mathsf{B}'_X)$ asserting the existence of a parameter-free Banach functional on
continuous injections of $X$. -/
def ModelsContBanachCompact {M : TypeStructure} (X : CodedCSMS M) : Prop :=
  ∃ B', IsContBanachCompactFunctional X B'

/-- Forward direction of Theorem 7.3: over $\mathsf{RCA}_0^\omega + (\exists^2)$,
every compact coded complete separable metric space $X$ admits a parameter-free Banach functional
$B'_X(f, g) = B_X(f, g, \max(M(f), M(g)))$ on continuous injections. -/
theorem modelsContBanachCompact_of_modelsExists2 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hEx : M.ModelsExists2) {X : CodedCSMS M} (hCmp : X.IsCompact) :
    ModelsContBanachCompact X := by
  let hC := hRCA.1
  let hA := hRCA.2.1
  obtain ⟨Φ, hΦ⟩ := (modelsModulusM_iff.mp (modelsModulusM_of_modelsExists2 hRCA hEx)) X X hCmp
  obtain ⟨B, hB⟩ := modelsBanachCompact_of_modelsExists2 hRCA hEx hCmp
  let jointMod : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      ((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| lam hC <|
      .app (.app (.val (opMax hC hA)) (.app (.app (.val Φ) v2) .here))
        (.app (.app (.val Φ) v1) .here)).compile
  let B' : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      ((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <|
      .app (.app (.app (.val B) v1) .here) (.app (.app (.val jointMod) v1) .here)).compile
  refine ⟨B', fun f g hContF hContG hInjF hInjG ↦ ?_⟩
  let h := M.app (M.app jointMod f) g
  have hh_ev (k : M.natCarrier) :
      M.evalNat1 h k = max (M.evalNat1 (M.app Φ f) k) (M.evalNat1 (M.app Φ g) k) := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [h, jointMod, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2,
      app_base_b (M.app Φ f), app_base_b (M.app Φ g), toNat_app_opMax, M.toNat_ofNat]
  have hModF : X.IsModulusUniformCont X f h :=
    (X.isModulusUniformCont_iff X).mpr fun k x y hx hy hxy ↦
      ((X.isModulusUniformCont_iff X).mp (hΦ f hContF)) k x y hx hy
        (X.distLtPow2_mono (by rw [hh_ev]; exact le_max_left _ _) hxy)
  have hModG : X.IsModulusUniformCont X g h :=
    (X.isModulusUniformCont_iff X).mpr fun k x y hx hy hxy ↦
      ((X.isModulusUniformCont_iff X).mp (hΦ g hContG)) k x y hx hy
        (X.distLtPow2_mono (by rw [hh_ev]; exact le_max_right _ _) hxy)
  have hB'_eq : M.app (M.app B' f) g = M.app (M.app (M.app B f) g) h := by
    simp only [B', h, compile_lam2, eval_app, eval_val, eval_here, eval_v1]
  simpa only [hB'_eq] using hB f g h hInjF hInjG hModF hModG

/-- Forgetful reduction $(\mathsf{B}'_X) \to (\mathsf{B}_X)$: any parameter-free Banach functional
on continuous injections induces a Banach functional on uniformly continuous injections by ignoring
the explicit modulus argument. -/
theorem modelsBanachCompact_of_modelsContBanachCompact {M : TypeStructure} (hC : M.HasCombinators)
    {X : CodedCSMS M} (hB' : ModelsContBanachCompact X) : ModelsBanachCompact X := by
  obtain ⟨B', hB'_spec⟩ := hB'
  let B : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      ((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| lam hC <| .app (.app (.val B') v2) v1).compile
  refine ⟨B, fun f g h hInjF hInjG hModF hModG ↦ ?_⟩
  have hMP_F := ((X.isMap_iff X).mp ((X.isInj_iff X).mp hInjF).1).1
  have hMP_G := ((X.isMap_iff X).mp ((X.isInj_iff X).mp hInjG).1).1
  have hB_eq : M.app (M.app (M.app B f) g) h = M.app (M.app B' f) g := by
    simp only [B, compile_lam3, eval_app, eval_val, eval_v1, eval_v2]
  simpa only [hB_eq] using hB'_spec f g (hModF.isCont hMP_F) (hModG.isCont hMP_G) hInjF hInjG

/-- **Repaired Theorem 7.3**: over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$
is equivalent to the existence on every compact coded complete separable metric space $X$ of a
parameter-free Banach functional $B'_X$ on continuous injections $X \to X$. -/
theorem modelsExists2_iff_forall_compact_contBanachCompact {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) :
    M.ModelsExists2 ↔ ∀ X : CodedCSMS M, X.IsCompact → ModelsContBanachCompact X :=
  ⟨fun hEx _ hCmp ↦ modelsContBanachCompact_of_modelsExists2 hRCA hEx hCmp,
    fun hall ↦ modelsExists2_of_banachCompact_cantor hRCA
      (modelsBanachCompact_of_modelsContBanachCompact hRCA.1
        (hall (cantorCSMS hRCA) (isCompact_cantorCSMS hRCA)))⟩

/-- Four-way equivalence form of repaired Theorem 7.3 matching Theorem 6.8. -/
theorem modelsExists2_tfae_contBanachCompact {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    List.TFAE [M.ModelsExists2,
      ∀ X : CodedCSMS M, X.IsCompact → ModelsContBanachCompact X,
      ModelsContBanachCompact (unitIntervalCSMS hRCA),
      ModelsContBanachCompact (cantorCSMS hRCA)] := by
  tfae_have 1 → 2 := fun hEx X hCmp ↦ modelsContBanachCompact_of_modelsExists2 hRCA hEx hCmp
  tfae_have 2 → 3 := fun hall ↦ hall (unitIntervalCSMS hRCA) (isCompact_unitIntervalCSMS hRCA)
  tfae_have 3 → 1 := fun hB' ↦ modelsExists2_of_banachCompact_unitInterval hRCA
    (modelsBanachCompact_of_modelsContBanachCompact hRCA.1 hB')
  tfae_have 2 → 4 := fun hall ↦ hall (cantorCSMS hRCA) (isCompact_cantorCSMS hRCA)
  tfae_have 4 → 1 := fun hB' ↦ modelsExists2_of_banachCompact_cantor hRCA
    (modelsBanachCompact_of_modelsContBanachCompact hRCA.1 hB')
  tfae_finish

end Papers.arxiv_2303_05355
