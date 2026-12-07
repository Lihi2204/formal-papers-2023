module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffry L. Hirst, Carl Mummert, "Banach's
   theorem in higher order reverse mathematics", arXiv:2303.05355 (v2),
   https://arxiv.org/abs/2303.05355, DOI: https://doi.org/10.3233/COM-230453. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05355.CompactInverse

import Mathlib.Data.List.TFAE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Banach's Theorem on Compact Complete Separable Metric Spaces

This module formalizes the second half of Section 6 (Definition 6.6, Lemma 6.7, and Theorem 6.8)
of Jeffry L. Hirst and Carl Mummert, *Banach's theorem in higher order reverse mathematics*
(`main.tex`, `arXiv:2303.05355v2`), over Kohlenbach's base system
$\mathsf{RCA}_0^\omega$:

1. **Banach functionals on coded metric spaces (`IsBanachCompactFunctional`,
   `ModelsBanachCompact`, Definition 6.6)**: principle $(\mathsf{B}_X)$ asserting the existence of
   a functional $B_X(f, g, h)$ producing a Banach bijection $H : X \to X$ for every pair of
   injections $f, g : X \to X$ with common modulus of uniform continuity $h$.
2. **Forward direction from $(\exists^2)$ (`modelsBanachCompact_of_modelsExists2`, Lemma 6.7 /
   `\label{Bmetriclemma}`)**: over $\mathsf{RCA}_0^\omega + (\exists^2)$, every compact coded
   complete separable metric space $X$ satisfies $(\mathsf{B}_X)$ via finite-net ancestor-chain
   halting indicators, $\mathsf{LLPO}_{\min}$ parity selection, and the pre-image selector of
   Lemma 6.4.
3. **Reversals on $[0, 1]$ and $2^{\mathbb{N}}$ and four-way equivalence
   (`modelsExists2_of_banachCompact_unitInterval`, `modelsExists2_of_banachCompact_cantor`,
   `modelsExists2_tfae_banachCompact`, Theorem 6.8 / `\label{Bmetric}`)**: over
   $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$, $(\forall \text{compact } X)\;(\mathsf{B}_X)$,
   $(\mathsf{B}_{[0,1]})$, and $(\mathsf{B}_{2^{\mathbb{N}}})$ are pairwise equivalent, separated
   by `TypeStructure.full` and `TypeStructure.continuous`.
-/

@[expose] public section

open scoped SimpleType

namespace Papers.arxiv_2303_05355

open TypeStructure
open TypeStructure.CombTerm (lam compile_lam compile_lam2 compile_lam3 eval_lam eval_app eval_val
  eval_here eval_v1 eval_v2 eval_v3 eval_v4 v1 v2 v3 v4)
open ExpArith (exp2 exp2_pos exp2_mono exp2_add exp2_succ_eq_two_mul mPair mUnpair1 mUnpair2
  mUnpair1_mPair mUnpair2_mPair subM add_one_le_iff lt_add_one_iff)

/-! ### 1. Definition 6.6: Banach Functionals on Coded Metric Spaces -/

/-- Specification of a Banach functional $B_X$ on a coded complete separable metric space $X$
(`main.tex` Definition 6.6): for any injections $f, g : X \to X$ sharing a common modulus of
uniform continuity $h$, $H = B_X(f, g, h)$ is a bijection $X \to X$ such that for every $x \in X$,
either $H(x) =_X f(x)$ or $g(H(x)) =_X x$. -/
def IsBanachCompactFunctional {M : TypeStructure} (X : CodedCSMS M)
    (B : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      ((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base))) : Prop :=
  ∀ (f g : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
    (h : M.carrier (.base ⇒ .base)),
    X.IsInj X f → X.IsInj X g →
    X.IsModulusUniformCont X f h → X.IsModulusUniformCont X g h →
    let H := M.app (M.app (M.app B f) g) h
    X.IsBij X H ∧
    ∀ x : M.carrier (.base ⇒ .base), X.IsPoint x →
      X.PointEq (M.app H x) (M.app f x) ∨ X.PointEq (M.app g (M.app H x)) x

/-- Principle $(\mathsf{B}_X)$ asserting the existence of a Banach functional on $X$. -/
def ModelsBanachCompact {M : TypeStructure} (X : CodedCSMS M) : Prop :=
  ∃ B, IsBanachCompactFunctional X B

/-! ### 2. Tuple Indexing and Finite-Net Ancestor Chains for Lemma 6.7 -/

section ChainConstruction

private theorem compile_lam4 {M : TypeStructure} (hC : M.HasCombinators)
    {σ₀ σ₁ σ₂ σ₃ τ : SimpleType} (t : CombTerm M [σ₃, σ₂, σ₁, σ₀] τ)
    (a : M.carrier σ₀) (b : M.carrier σ₁) (c : M.carrier σ₂) (d : M.carrier σ₃) :
    M.app (M.app (M.app (M.app ((((t.lam hC).lam hC).lam hC).lam hC).compile a) b) c) d =
      t.eval (d, c, b, a, PUnit.unit) := by
  rw [compile_lam3, eval_lam]

private theorem compile_lam5 {M : TypeStructure} (hC : M.HasCombinators)
    {σ₀ σ₁ σ₂ σ₃ σ₄ τ : SimpleType} (t : CombTerm M [σ₄, σ₃, σ₂, σ₁, σ₀] τ)
    (a : M.carrier σ₀) (b : M.carrier σ₁) (c : M.carrier σ₂) (d : M.carrier σ₃)
    (e : M.carrier σ₄) :
    M.app (M.app (M.app (M.app (M.app (((((t.lam hC).lam hC).lam hC).lam hC).lam hC).compile
      a) b) c) d) e = t.eval (e, d, c, b, a, PUnit.unit) := by
  rw [compile_lam4, eval_lam]

private theorem compile_lam6 {M : TypeStructure} (hC : M.HasCombinators)
    {σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ τ : SimpleType} (t : CombTerm M [σ₅, σ₄, σ₃, σ₂, σ₁, σ₀] τ)
    (a : M.carrier σ₀) (b : M.carrier σ₁) (c : M.carrier σ₂) (d : M.carrier σ₃)
    (e : M.carrier σ₄) (f : M.carrier σ₅) :
    M.app (M.app (M.app (M.app (M.app (M.app
      ((((((t.lam hC).lam hC).lam hC).lam hC).lam hC).lam hC).compile a) b) c) d) e) f =
      t.eval (f, e, d, c, b, a, PUnit.unit) := by
  rw [compile_lam5, eval_lam]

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

private theorem app_nat1 {M : TypeStructure} {op : M.carrier (.base ⇒ .base)}
    {f : M.natCarrier → M.natCarrier} (h : ∀ a, M.app op (M.ofNat a) = M.ofNat (f a))
    (x : M.carrier .base) : M.app op x = M.ofNat (f (M.toNat x)) := by
  conv_lhs => rw [← M.ofNat_toNat x, h]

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

/-- Iterated `mUnpair2` operator `opIterUnpair2 c t = mUnpair2^[t] c`. -/
private noncomputable def opIterUnpair2 {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base ⇒ .base) :=
  let step : CombTerm M [] (.base ⇒ .base ⇒ .base) :=
    lam hC <| lam hC <| .app (.val (opMUnpair2 hC hA)) .here
  (lam hC <| lam hC <|
    .app (.app (.app (.val (opNatRec0 hA)) v1) (.there (.there step))) .here).compile

private theorem evalNat1_opIterUnpair2_zero {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (c : M.natCarrier) :
    M.evalNat1 (M.app (opIterUnpair2 hC hA) (M.ofNat c)) 0 = c := by
  simp only [opIterUnpair2, M.evalNat1_def, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
    CombTerm.eval_there, eval_opNatRec0_zero, M.toNat_ofNat]

private theorem evalNat1_opIterUnpair2_succ_step {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (c t : M.natCarrier) :
    M.evalNat1 (M.app (opIterUnpair2 hC hA) (M.ofNat c)) (t + 1) =
      mUnpair2 (M.evalNat1 (M.app (opIterUnpair2 hC hA) (M.ofNat c)) t) := by
  set cur := M.evalNat1 (M.app (opIterUnpair2 hC hA) (M.ofNat c)) t
  let stepOp : M.carrier (.base ⇒ .base ⇒ .base) :=
    (lam hC (σ := .base) (Γ := []) <| lam hC <|
      .app (.val (opMUnpair2 hC hA)) .here).eval PUnit.unit
  have happ (n : M.natCarrier) : M.app (M.app (opIterUnpair2 hC hA) (M.ofNat c)) (M.ofNat n) =
      M.app (M.app (M.app (opNatRec0 hA) (M.ofNat c)) stepOp) (M.ofNat n) := by
    simp only [opIterUnpair2, stepOp, compile_lam2, eval_app, eval_val, eval_here, eval_v1,
      CombTerm.eval_there]
  rw [M.evalNat1_def, happ (t + 1), eval_opNatRec0_succ, ← happ t,
    show M.app (M.app (opIterUnpair2 hC hA) (M.ofNat c)) (M.ofNat t) = M.ofNat cur from
      (M.ofNat_toNat _).symm]
  simp only [stepOp, eval_lam, eval_app, eval_val, eval_here, app_opMUnpair2 hC hA hQF hI0,
    M.toNat_ofNat]

private theorem evalNat1_opIterUnpair2_shift {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (c t : M.natCarrier) :
    M.evalNat1 (M.app (opIterUnpair2 hC hA) (M.ofNat c)) (t + 1) =
      M.evalNat1 (M.app (opIterUnpair2 hC hA) (M.ofNat (mUnpair2 c))) t := by
  let lhs := (lam hC <| .app (.app (.val (opIterUnpair2 hC hA)) (.val (M.ofNat c)))
    (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))).compile
  let rhs := M.app (opIterUnpair2 hC hA) (M.ofNat (mUnpair2 c))
  have hlhs (k : M.natCarrier) :
      M.evalNat1 lhs k = M.evalNat1 (M.app (opIterUnpair2 hC hA) (M.ofNat c)) (k + 1) := by
    simp only [lhs, M.evalNat1_def, compile_lam, eval_app, eval_val, eval_here, app_opAdd]
  let chk := (lam hC <| .app (.app (.val (opEqInd hA)) (.app (.val lhs) .here))
    (.app (.val rhs) .here)).compile
  have hchk (k : M.natCarrier) : M.evalNat1 chk k ≤ 1 ∧
      (M.evalNat1 chk k = 1 ↔ M.evalNat1 lhs k = M.evalNat1 rhs k) := by
    have hchk_ev : M.evalNat1 chk k =
        M.toNat (M.app (M.app (opEqInd hA) (M.ofNat (M.evalNat1 lhs k)))
          (M.ofNat (M.evalNat1 rhs k))) := by
      conv_lhs => rw [M.evalNat1_def]
      simp only [chk, compile_lam, eval_app, eval_val, eval_here, app_base_b lhs, app_base_b rhs,
        M.toNat_ofNat]
    rw [hchk_ev]
    exact ⟨eval_opEqInd_le hA _ _, eval_opEqInd_eq_one_iff hA _ _⟩
  rw [← hlhs t]
  refine hQF.ind_bool hC hA chk (fun k ↦ (hchk k).1) (fun k ↦ M.evalNat1 lhs k = M.evalNat1 rhs k)
    (fun k ↦ (hchk k).2) ?_ (fun k ih ↦ ?_) t
  · rw [hlhs 0, evalNat1_opIterUnpair2_succ_step hC hA hQF hI0 c 0,
      evalNat1_opIterUnpair2_zero, evalNat1_opIterUnpair2_zero]
  · rw [hlhs (k + 1), evalNat1_opIterUnpair2_succ_step hC hA hQF hI0 c (k + 1), ← hlhs k, ih,
      ← evalNat1_opIterUnpair2_succ_step hC hA hQF hI0 (mUnpair2 c) k]

/-- Extracts the $t$-th Cantor component `mUnpair1 (mUnpair2^[t] c)` of a right-nested tuple `c`. -/
private noncomputable def opAtPair {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier (.base ⇒ .base ⇒ .base) :=
  (lam hC <| lam hC <| .app (.val (opMUnpair1 hC hA))
    (.app (.app (.val (opIterUnpair2 hC hA)) v1) .here)).compile

private noncomputable def atPair {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (c t : M.natCarrier) : M.natCarrier :=
  M.toNat (M.app (M.app (opAtPair hC hA) (M.ofNat c)) (M.ofNat t))

private theorem app_opAtPair {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (c t : M.natCarrier) :
    M.app (M.app (opAtPair hC hA) (M.ofNat c)) (M.ofNat t) = M.ofNat (atPair hC hA c t) :=
  (M.ofNat_toNat _).symm

private theorem atPair_zero {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (c : M.natCarrier) : atPair hC hA c 0 = mUnpair1 c := by
  dsimp only [atPair, opAtPair]
  simp only [compile_lam2, eval_app, eval_val, eval_here, eval_v1]
  rw [show M.app (M.app (opIterUnpair2 hC hA) (M.ofNat c)) (M.ofNat 0) =
      M.ofNat (M.evalNat1 (M.app (opIterUnpair2 hC hA) (M.ofNat c)) 0) from
      (M.ofNat_toNat _).symm,
    evalNat1_opIterUnpair2_zero, app_opMUnpair1 hC hA hQF hI0, M.toNat_ofNat]

private theorem atPair_succ {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)} (hI0 : ModelsISigma 0 M.natCarrier 𝒮)
    (c t : M.natCarrier) : atPair hC hA c (t + 1) = atPair hC hA (mUnpair2 c) t := by
  dsimp only [atPair, opAtPair]
  simp only [compile_lam2, eval_app, eval_val, eval_here, eval_v1]
  rw [show M.app (M.app (opIterUnpair2 hC hA) (M.ofNat c)) (M.ofNat (t + 1)) =
      M.ofNat (M.evalNat1 (M.app (opIterUnpair2 hC hA) (M.ofNat c)) (t + 1)) from
      (M.ofNat_toNat _).symm,
    show M.app (M.app (opIterUnpair2 hC hA) (M.ofNat (mUnpair2 c))) (M.ofNat t) =
      M.ofNat (M.evalNat1 (M.app (opIterUnpair2 hC hA) (M.ofNat (mUnpair2 c))) t) from
      (M.ofNat_toNat _).symm,
    evalNat1_opIterUnpair2_shift hC hA hQF hI0 c t]

section ChainOps

variable {M : TypeStructure} (X : CodedCSMS M) (hC : M.HasCombinators) (hA : M.HasArithOps)
  (E : M.carrier ((.base ⇒ .base) ⇒ .base))
  (lenSeq : M.carrier (.base ⇒ .base)) (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base))

/-- Net point `ptNet (mUnpair1 (atPair c t)) (mUnpair2 (atPair c t))` decoded at slot `t` of `c`. -/
private noncomputable def opChainPt : M.carrier (.base ⇒ .base ⇒ (.base ⇒ .base)) :=
  (lam hC <| lam hC <|
    let p := .app (.app (.val (opAtPair hC hA)) v1) .here
    .app (.app (.val ptNet) (.app (.val (opMUnpair1 hC hA)) p))
      (.app (.val (opMUnpair2 hC hA)) p)).compile

private theorem app_opChainPt (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (c t : M.natCarrier) :
    M.app (M.app (opChainPt hC hA ptNet) (M.ofNat c)) (M.ofNat t) =
      M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA c t))))
        (M.ofNat (mUnpair2 (atPair hC hA c t))) := by
  simp only [opChainPt, compile_lam2, eval_app, eval_val, eval_here, eval_v1, app_opAtPair,
    app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0]

/-- Alternating step operator $\psi_t(v)$: returns $f(v)$ if $t \bmod 2 = 0$ and $g(v)$ if
$t \bmod 2 \neq 0$. -/
private noncomputable def opAltStep :
    M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ ((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      .base ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  (lam hC <| lam hC <| lam hC <| lam hC <|
    .app (.app (.app (.val (opItePt hC hA)) (.app (.val (opMod2 hC hA)) v1))
      (.app v2 .here)) (.app v3 .here)).compile

private theorem app_opAltStep (hQF : M.ModelsQFIA)
    (f g : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) (t : M.natCarrier)
    (v : M.carrier (.base ⇒ .base)) [Decidable (ExpArith.modM t 2 = 0)] :
    M.app (M.app (M.app (M.app (opAltStep hC hA) f) g) (M.ofNat t)) v =
      if ExpArith.modM t 2 = 0 then M.app f v else M.app g v := by
  rw [opAltStep, compile_lam4]
  simp only [eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3]
  have hm : M.toNat (M.app (opMod2 hC hA) (M.ofNat t)) = ExpArith.modM t 2 :=
    evalNat1_opMod2 hC hA hQF t
  split_ifs with h0
  · exact app_opItePt_of_eq_zero hC hA (hm.trans h0) _ _
  · exact app_opItePt_of_ne_zero hC hA (fun hz ↦ h0 (hm.symm.trans hz)) _ _

/-- Boolean indicator testing whether `c` encodes a valid $(r + 1)$-step $(f, g)$-ancestor chain
for `x` at precision $2^{-m}$. -/
private noncomputable def opValidChain :
    M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ ((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      (.base ⇒ .base) ⇒ .base ⇒ .base ⇒ .base ⇒ .base) :=
  let dBool := opDistLtPow2Bool X hC hA E
  let cPt := opChainPt hC hA ptNet
  let altOp := opAltStep hC hA
  (lam hC <| lam hC <| lam hC <| lam hC <| lam hC <| lam hC <|
    let inBoundsPred := lam hC <|
      let p := .app (.app (.val (opAtPair hC hA)) v1) .here
      .app (.val (opNot01 hC hA)) (.app (.app (.val (opLeInd hA))
        (.app (.val (opMUnpair1 hC hA)) p))
        (.app (.val lenSeq) (.app (.val (opMUnpair2 hC hA)) p)))
    let condBounds := .app (.app (.val (opBddAll hC hA)) inBoundsPred) v2
    let condHead := .app (.app (.app (.val dBool)
      (.app v4 (.app (.app (.val cPt) .here) (.val (M.ofNat 0))))) v3) v1
    let linkPred := lam hC <|
      let uCur := .app (.app (.val cPt) v1) .here
      let uNext := .app (.app (.val cPt) v1)
        (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))
      let mapped := .app (.app (.app (.app (.val altOp) (.there (.there v4))) (.there v4)) .here)
        uNext
      .app (.val (opNot01 hC hA)) (.app (.app (.app (.val dBool) mapped) uCur) v2)
    let condLinks := .app (.app (.app (.val (opIte01 hC hA))
      (.app (.app (.val (opLeInd hA)) (.val (M.ofNat 1))) v2))
      (.app (.app (.val (opBddAll hC hA)) linkPred)
        (.app (.app (.val (opSub hC hA)) v2) (.val (M.ofNat 1)))))
      (.val (M.ofNat 1))
    .app (.app (.val (opAnd01 hC hA)) condBounds)
      (.app (.app (.val (opAnd01 hC hA)) condHead) condLinks)).compile

private def ValidChainProp {M : TypeStructure} (X : CodedCSMS M) (hC : M.HasCombinators)
    (hA : M.HasArithOps) (lenSeq : M.carrier (.base ⇒ .base))
    (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base))
    (f g : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) (x : M.carrier (.base ⇒ .base))
    (r m c : M.natCarrier) : Prop :=
  (∀ t ≤ r, mUnpair1 (atPair hC hA c t) ≤ M.evalNat1 lenSeq (mUnpair2 (atPair hC hA c t))) ∧
  X.DistLtPow2 (M.app g (M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA c 0))))
    (M.ofNat (mUnpair2 (atPair hC hA c 0))))) x m ∧
  ∀ t, t + 1 ≤ r →
    let uCur := M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA c t))))
      (M.ofNat (mUnpair2 (atPair hC hA c t)))
    let uNext := M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA c (t + 1)))))
      (M.ofNat (mUnpair2 (atPair hC hA c (t + 1))))
    X.DistLtPow2 (if ExpArith.modM t 2 = 0 then M.app f uNext else M.app g uNext) uCur m

private theorem opValidChain_spec (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (hE : M.IsKleeneExists2On E)
    (f g : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) (x : M.carrier (.base ⇒ .base))
    (r m c : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (M.app (M.app (M.app
        (opValidChain X hC hA E lenSeq ptNet) f) g) x) (M.ofNat r)) (M.ofNat m)) (M.ofNat c)) ≤ 1 ∧
      (M.toNat (M.app (M.app (M.app (M.app (M.app (M.app
          (opValidChain X hC hA E lenSeq ptNet) f) g) x) (M.ofNat r))
          (M.ofNat m)) (M.ofNat c)) = 1 ↔
        ValidChainProp X hC hA lenSeq ptNet f g x r m c) := by
  classical
  let dBool := opDistLtPow2Bool X hC hA E
  let cPt := opChainPt hC hA ptNet
  let altOp := opAltStep hC hA
  let inB : M.carrier (.base ⇒ .base) :=
    (lam hC <|
      let p := .app (.app (.val (opAtPair hC hA)) (.val (M.ofNat c))) .here
      .app (.val (opNot01 hC hA)) (.app (.app (.val (opLeInd hA))
        (.app (.val (opMUnpair1 hC hA)) p))
        (.app (.val lenSeq) (.app (.val (opMUnpair2 hC hA)) p)))).compile
  let lnkP : M.carrier (.base ⇒ .base) :=
    (lam hC <|
      let uCur := .app (.app (.val cPt) (.val (M.ofNat c))) .here
      let uNext := .app (.app (.val cPt) (.val (M.ofNat c)))
        (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))
      let mapped := .app (.app (.app (.app (.val altOp) (.val f)) (.val g)) .here) uNext
      .app (.val (opNot01 hC hA)) (.app (.app (.app (.val dBool) mapped) uCur)
        (.val (M.ofNat m)))).compile
  set bVal := M.toNat (M.app (M.app (opBddAll hC hA) inB) (M.ofNat r))
  set u0 := M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA c 0))))
    (M.ofNat (mUnpair2 (atPair hC hA c 0)))
  set hVal := M.toNat (M.app (M.app (M.app dBool (M.app g u0)) x) (M.ofNat m))
  set lRaw := M.toNat (M.app (M.app (opBddAll hC hA) lnkP) (M.ofNat (subM r 1)))
  set lVal := if 1 ≤ r then lRaw else 1
  have hev : M.app (M.app (M.app (M.app (M.app (M.app
      (opValidChain X hC hA E lenSeq ptNet) f) g) x) (M.ofNat r)) (M.ofNat m)) (M.ofNat c) =
      M.app (M.app (opAnd01 hC hA) (M.ofNat bVal))
        (M.app (M.app (opAnd01 hC hA) (M.ofNat hVal)) (M.ofNat lVal)) := by
    rw [opValidChain, compile_lam6]
    simp only [eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3, eval_v4]
    have hinB : (lam hC (Γ := [.base, .base, .base, .base ⇒ .base,
        (.base ⇒ .base) ⇒ (.base ⇒ .base), (.base ⇒ .base) ⇒ (.base ⇒ .base)]) <|
        let p := .app (.app (.val (opAtPair hC hA)) v1) .here
        .app (.val (opNot01 hC hA)) (.app (.app (.val (opLeInd hA))
          (.app (.val (opMUnpair1 hC hA)) p))
          (.app (.val lenSeq) (.app (.val (opMUnpair2 hC hA)) p)))).eval
        (M.ofNat c, M.ofNat m, M.ofNat r, x, g, f, PUnit.unit) = inB := by
      refine M.ext_app fun t ↦ ?_
      simp only [inB, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1]
    have hlnkP : (lam hC (Γ := [.base, .base, .base, .base ⇒ .base,
        (.base ⇒ .base) ⇒ (.base ⇒ .base), (.base ⇒ .base) ⇒ (.base ⇒ .base)]) <|
        let uCur := .app (.app (.val cPt) v1) .here
        let uNext := .app (.app (.val cPt) v1)
          (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))
        let mapped := .app (.app (.app (.app (.val altOp) (.there (.there v4))) (.there v4)) .here)
          uNext
        .app (.val (opNot01 hC hA)) (.app (.app (.app (.val dBool) mapped) uCur) v2)).eval
        (M.ofNat c, M.ofNat m, M.ofNat r, x, g, f, PUnit.unit) = lnkP := by
      refine M.ext_app fun t ↦ ?_
      simp only [lnkP, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2,
        eval_v4, CombTerm.eval_there]
    rw [hinB, hlnkP, show M.app (M.app cPt (M.ofNat c)) (M.ofNat 0) = u0 from
        app_opChainPt hC hA ptNet hQF hI0 c 0,
      show M.app (M.app (opBddAll hC hA) inB) (M.ofNat r) = M.ofNat bVal from
        (M.ofNat_toNat _).symm,
      show M.app (M.app (M.app dBool (M.app g u0)) x) (M.ofNat m) = M.ofNat hVal from
        (M.ofNat_toNat _).symm,
      app_opSub hC hA hQF,
      show M.app (M.app (opBddAll hC hA) lnkP) (M.ofNat (subM r 1)) = M.ofNat lRaw from
        (M.ofNat_toNat _).symm,
      app_opLeInd_b, app_opIte01_b]
    simp only [M.toNat_ofNat]
    congr 2; dsimp only [lVal]
    by_cases hr1 : 1 ≤ r <;> simp [hr1]
  rw [hev, ← M.ofNat_toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat hVal)) (M.ofNat lVal))]
  refine ⟨toNat_app_opAnd01_le hC hA _ _, (toNat_app_opAnd01_eq_one_iff hC hA _ _).trans ?_⟩
  have hb_iff : bVal ≠ 0 ↔
      ∀ t ≤ r, mUnpair1 (atPair hC hA c t) ≤ M.evalNat1 lenSeq (mUnpair2 (atPair hC hA c t)) := by
    rw [show (bVal ≠ 0) ↔ bVal = 1 from
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opBddAll_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩,
      toNat_app_opBddAll_eq_one_iff hC hA hQF]
    refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
    conv_lhs => rw [M.evalNat1_def]
    simp only [inB, compile_lam, eval_app, eval_val, eval_here, app_opAtPair,
      app_opMUnpair1 hC hA hQF hI0, app_opMUnpair2 hC hA hQF hI0, app_base_b lenSeq,
      app_opLeInd_b, app_opNot01_b, M.toNat_ofNat]
    by_cases hle :
        mUnpair1 (atPair hC hA c t) ≤ M.evalNat1 lenSeq (mUnpair2 (atPair hC hA c t)) <;>
      simp [hle]
  have hh_sp := opDistLtPow2Bool_spec X hC hA hE (M.app g u0) x m
  have hh_iff : hVal ≠ 0 ↔ X.DistLtPow2 (M.app g u0) x m := by
    have hh_ne : hVal ≠ 0 ↔ hVal = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero hh_sp.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
    exact hh_ne.trans hh_sp.2
  have hl_iff : lVal ≠ 0 ↔ ∀ t, t + 1 ≤ r →
      let uCur := M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA c t))))
        (M.ofNat (mUnpair2 (atPair hC hA c t)))
      let uNext := M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA c (t + 1)))))
        (M.ofNat (mUnpair2 (atPair hC hA c (t + 1))))
      X.DistLtPow2 (if ExpArith.modM t 2 = 0 then M.app f uNext else M.app g uNext) uCur m := by
    dsimp only [lVal]; by_cases hr1 : 1 ≤ r
    · rw [ite_eq_left hr1, show (lRaw ≠ 0) ↔ lRaw = 1 from
        ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opBddAll_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩,
        toNat_app_opBddAll_eq_one_iff hC hA hQF]
      have ht_le (t : M.natCarrier) : t ≤ subM r 1 ↔ t + 1 ≤ r := by
        conv_rhs => rw [← ExpArith.subM_add_cancel hr1]
        exact ⟨fun h ↦ add_le_add_left h 1,
          fun h ↦ not_lt.mp fun hgt ↦ not_lt_of_ge h (add_lt_add_left hgt 1)⟩
      refine forall_congr' fun t ↦ (imp_congr_left (ht_le t)).trans (imp_congr_right fun _ ↦ ?_)
      set uCur := M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA c t))))
        (M.ofNat (mUnpair2 (atPair hC hA c t)))
      set uNext := M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA c (t + 1)))))
        (M.ofNat (mUnpair2 (atPair hC hA c (t + 1))))
      set mapped := if ExpArith.modM t 2 = 0 then M.app f uNext else M.app g uNext
      conv_lhs => rw [M.evalNat1_def]
      simp only [lnkP, compile_lam, eval_app, eval_val, eval_here, app_opAdd,
        show M.app (M.app cPt (M.ofNat c)) (M.ofNat t) = uCur from
          app_opChainPt hC hA ptNet hQF hI0 c t,
        show M.app (M.app cPt (M.ofNat c)) (M.ofNat (t + 1)) = uNext from
          app_opChainPt hC hA ptNet hQF hI0 c (t + 1),
        show M.app (M.app (M.app (M.app altOp f) g) (M.ofNat t)) uNext = mapped from
          app_opAltStep hC hA hQF f g t uNext]
      set dVal := M.toNat (M.app (M.app (M.app dBool mapped) uCur) (M.ofNat m))
      rw [show M.app (M.app (M.app dBool mapped) uCur) (M.ofNat m) = M.ofNat dVal from
          (M.ofNat_toNat _).symm, ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
      have hsp := opDistLtPow2Bool_spec X hC hA hE mapped uCur m
      have hne_iff : dVal ≠ 0 ↔ dVal = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero hsp.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
      exact hne_iff.trans hsp.2
    · rw [ite_eq_right hr1]; simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
      intro t ht; exact absurd (le_trans le_add_self ht) hr1
  have h2_iff : M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat hVal)) (M.ofNat lVal)) ≠ 0 ↔
      hVal ≠ 0 ∧ lVal ≠ 0 := by
    rw [show (M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat hVal)) (M.ofNat lVal)) ≠ 0) ↔
        M.toNat (M.app (M.app (opAnd01 hC hA) (M.ofNat hVal)) (M.ofNat lVal)) = 1 from
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opAnd01_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩,
      toNat_app_opAnd01_eq_one_iff]
  exact and_congr hb_iff (h2_iff.trans (and_congr hh_iff hl_iff))

/-- Ancestor-chain indicator functional $P(f, g, x)(n) \in \{0, 1\}$: returns $1$ at $n = 0$, and
at $n = r + 1$ returns $1$ iff for every $m$ there exists a valid precision-$m$ net chain of length
$r + 1$ ending at $x$. -/
private noncomputable def opChainP :
    M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ ((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      (.base ⇒ .base) ⇒ .base ⇒ .base) :=
  let vCh := opValidChain X hC hA E lenSeq ptNet
  (lam hC <| lam hC <| lam hC <| lam hC <|
    let hasChainAtM := lam hC <|
      .app (.val (opNot01 hC hA)) (.app (.val E) (lam hC <|
        .app (.val (opNot01 hC hA))
          (.app (.app (.app (.app (.app (.app (.val vCh) (.there (.there v3))) (.there v3)) v3)
            (.app (.app (.val (opSub hC hA)) v2) (.val (M.ofNat 1)))) v1) .here)))
    .app (.app (.app (.val (opIte01 hC hA))
      (.app (.app (.val (opLeInd hA)) (.val (M.ofNat 1))) .here))
      (.app (.val E) hasChainAtM)) (.val (M.ofNat 1))).compile

private theorem opChainP_zero (f g : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
    (x : M.carrier (.base ⇒ .base)) :
    M.evalNat1 (M.app (M.app (M.app (opChainP X hC hA E lenSeq ptNet) f) g) x) 0 = 1 := by
  conv_lhs => rw [M.evalNat1_def, opChainP, compile_lam4]
  simp only [eval_app, eval_val, eval_here,
    app_opLeInd_b, app_opIte01_b, M.toNat_ofNat]
  have hnot1 : ¬ ((1 : M.natCarrier) ≤ 0) := not_le_of_gt zero_lt_one
  simp [hnot1]

private theorem opChainP_succ (hQF : M.ModelsQFIA) {𝒮 : Set (Set M.natCarrier)}
    (hI0 : ModelsISigma 0 M.natCarrier 𝒮) (hE : M.IsKleeneExists2On E)
    (f g : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))) (x : M.carrier (.base ⇒ .base))
    (r : M.natCarrier) :
    M.evalNat1 (M.app (M.app (M.app (opChainP X hC hA E lenSeq ptNet) f) g) x) (r + 1) ≤ 1 ∧
      (M.evalNat1 (M.app (M.app (M.app (opChainP X hC hA E lenSeq ptNet) f) g) x) (r + 1) = 1 ↔
        ∀ m : M.natCarrier, ∃ c : M.natCarrier,
          ValidChainProp X hC hA lenSeq ptNet f g x r m c) := by
  let vCh := opValidChain X hC hA E lenSeq ptNet
  let mSeq : M.carrier (.base ⇒ .base) :=
    (lam hC <| .app (.val (opNot01 hC hA)) (.app (.val E) (lam hC <|
      .app (.val (opNot01 hC hA))
        (.app (.app (.app (.app (.app (.app (.val vCh) (.val f)) (.val g)) (.val x))
          (.val (M.ofNat r))) v1) .here)))).compile
  have hr1 : subM (r + 1) 1 = r := ExpArith.add_subM_cancel_right r 1
  have h1le : (1 : M.natCarrier) ≤ r + 1 := le_add_self
  have hev : M.evalNat1 (M.app (M.app (M.app (opChainP X hC hA E lenSeq ptNet) f) g) x) (r + 1) =
      M.evalApp2 E mSeq := by
    conv_lhs => rw [M.evalNat1_def, opChainP, compile_lam4]
    simp only [eval_app, eval_val, eval_here]
    have hm_eq : (lam hC (Γ := [.base, .base ⇒ .base, (.base ⇒ .base) ⇒ (.base ⇒ .base),
        (.base ⇒ .base) ⇒ (.base ⇒ .base)]) <|
        .app (.val (opNot01 hC hA)) (.app (.val E) (lam hC <|
          .app (.val (opNot01 hC hA))
            (.app (.app (.app (.app (.app (.app (.val vCh) (.there (.there v3))) (.there v3)) v3)
              (.app (.app (.val (opSub hC hA)) v2) (.val (M.ofNat 1)))) v1) .here)))).eval
        (M.ofNat (r + 1), x, g, f, PUnit.unit) = mSeq := by
      refine M.ext_app fun m ↦ ?_
      simp only [mSeq, compile_lam, eval_lam, eval_app, eval_val]
      congr 2; refine M.ext_app fun c ↦ ?_
      simp only [eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3,
        CombTerm.eval_there, app_opSub hC hA hQF, hr1]
    rw [hm_eq, app_opLeInd_b]
    simp only [M.toNat_ofNat]
    rw [ite_eq_left h1le, ← M.ofNat_toNat (M.app E mSeq),
      toNat_app_opIte01_of_ne_zero hC hA one_ne_zero, M.evalApp2_def]
  rw [hev]
  refine ⟨hE.1 mSeq, ?_⟩
  rw [show (M.evalApp2 E mSeq = 1) ↔ M.evalApp2 E mSeq ≠ 0 from
    ⟨fun h1 ↦ h1 ▸ one_ne_zero, eq_one_of_le_one_of_ne_zero (hE.1 mSeq)⟩, ne_eq, hE.2 mSeq]
  push Not
  refine forall_congr' fun m ↦ ?_
  let cSeq : M.carrier (.base ⇒ .base) :=
    (lam hC <| .app (.val (opNot01 hC hA))
      (.app (.app (.app (.app (.app (.app (.val vCh) (.val f)) (.val g)) (.val x))
        (.val (M.ofNat r))) (.val (M.ofNat m))) .here)).compile
  have hm_ev : M.evalNat1 mSeq m = M.evalNat1 (opNot01 hC hA) (M.evalApp2 E cSeq) := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [mSeq, compile_lam, eval_app, eval_val]
    have hc_eq : (lam hC (Γ := [.base]) <| .app (.val (opNot01 hC hA))
        (.app (.app (.app (.app (.app (.app (.val vCh) (.val f)) (.val g)) (.val x))
          (.val (M.ofNat r))) v1) .here)).eval (M.ofNat m, PUnit.unit) = cSeq := by
      refine M.ext_app fun c ↦ ?_
      simp only [cSeq, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1]
    rw [hc_eq, ← M.ofNat_toNat (M.app E cSeq), ← M.evalNat1_def, ← M.evalApp2_def]
  rw [hm_ev, show (M.evalNat1 (opNot01 hC hA) (M.evalApp2 E cSeq) ≠ 0) ↔
      M.evalNat1 (opNot01 hC hA) (M.evalApp2 E cSeq) = 1 from
    ⟨eq_one_of_le_one_of_ne_zero (evalNat1_opNot01_le hC hA _), fun h1 ↦ h1 ▸ one_ne_zero⟩,
    evalNat1_opNot01_eq_one_iff, hE.2 cSeq]
  refine exists_congr fun c ↦ ?_
  conv_lhs => rw [M.evalNat1_def]
  simp only [cSeq, compile_lam, eval_app, eval_val, eval_here]
  set vVal := M.toNat (M.app (M.app (M.app (M.app (M.app (M.app vCh f) g) x) (M.ofNat r))
    (M.ofNat m)) (M.ofNat c))
  rw [show M.app (M.app (M.app (M.app (M.app (M.app vCh f) g) x) (M.ofNat r))
      (M.ofNat m)) (M.ofNat c) = M.ofNat vVal from (M.ofNat_toNat _).symm,
    ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
  have hsp := opValidChain_spec X hC hA E lenSeq ptNet hQF hI0 hE f g x r m c
  have hne_iff : vVal ≠ 0 ↔ vVal = 1 :=
    ⟨eq_one_of_le_one_of_ne_zero hsp.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
  exact hne_iff.trans hsp.2

end ChainOps
end ChainConstruction

/-! ### 3. Lemma 6.7: $(\exists^2) \to (\mathsf{B}_X)$ on Compact $X$ -/

/-- **Lemma 6.7**: over $\mathsf{RCA}_0^\omega + (\exists^2)$, every
compact coded complete separable metric space $X$ satisfies $(\mathsf{B}_X)$. -/
theorem modelsBanachCompact_of_modelsExists2 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hEx : M.ModelsExists2) {X : CodedCSMS M} (hCmp : X.IsCompact) :
    ModelsBanachCompact X := by
  classical
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := hRCA.modelsRCA0.1.1
  have hEx' : M.ModelsExists2 := hEx
  obtain ⟨E, hE⟩ := hEx
  obtain ⟨μ, hμ⟩ := (modelsExists2_iff_modelsMu hRCA).mp hEx'
  obtain ⟨I, hI_pt, hI_sel, hI_map⟩ := exists_map_preimageSelector_of_modelsExists2 hRCA hEx' hCmp
  obtain ⟨R₀, hR₀⟩ :=
    (modelsLLPO_iff_modelsLLPOmin hRCA).mp ((modelsExists2_iff_modelsLLPO hRCA).mp hEx')
  obtain ⟨lenSeq, ptNet, hWit⟩ := (X.isCompact_iff).mp hCmp
  have hWit' := (X.isCompactWitness_iff).mp hWit
  -- Clamp `R₀` mod 2 so `Rmin α ≤ 1` and `IsLLPOminRealizer M Rmin`.
  let Rmin : M.carrier ((.base ⇒ .base) ⇒ .base) :=
    (lam hC (.app (.val (opMod2 hC hA)) (.app (.val R₀) .here))).compile
  have hRmin_le (α : M.carrier (.base ⇒ .base)) : M.evalApp2 Rmin α ≤ 1 := by
    simp only [Rmin, M.evalApp2_def, compile_lam, eval_app, eval_val, eval_here]
    rw [← M.ofNat_toNat (M.app R₀ α), ← M.evalNat1_def, evalNat1_opMod2 hC hA hQF,
      ← M.evalApp2_def]
    exact lt_add_one_iff.mp (by
      simpa only [one_add_one_eq_two] using
        ExpArith.modM_lt hI0 (a := M.evalApp2 R₀ α) ExpArith.two_pos)
  have hRmin_spec : IsLLPOminRealizer M Rmin := fun α n t htn hαt hmin ↦ by
    have hev : M.evalApp2 Rmin α = ExpArith.modM (M.evalApp2 R₀ α) 2 := by
      simp only [Rmin, M.evalApp2_def, compile_lam, eval_app, eval_val, eval_here]
      rw [← M.ofNat_toNat (M.app R₀ α), ← M.evalNat1_def, evalNat1_opMod2 hC hA hQF]
      simp only [M.toNat_ofNat]
    have hlt := ExpArith.modM_lt hI0 (a := M.evalApp2 R₀ α) ExpArith.two_pos
    rw [hev, (ExpArith.divM_eq_and_modM_eq (q := 0) (r := ExpArith.modM (M.evalApp2 R₀ α) 2)
      (by ring) hlt).2]
    exact hR₀ α n t htn hαt hmin
  let P_op := opChainP X hC hA E lenSeq ptNet
  -- `T(f, g, x) = 1` if `E(P(f, g, x)) ≠ 0`, else `Rmin(P(f, g, x))`
  let T_op : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      ((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base) ⇒ .base) :=
    (lam hC <| lam hC <| lam hC <|
      let px := .app (.app (.app (.val P_op) v2) v1) .here
      .app (.app (.app (.val (opIte01 hC hA)) (.app (.val E) px)) (.val (M.ofNat 1)))
        (.app (.val Rmin) px)).compile
  -- `B(f, g, h, x) = if T(f, g, x) ≠ 0 then f(x) else I(g, h)(x)`
  let B : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      ((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒ (.base ⇒ .base) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| lam hC <| lam hC <|
      .app (.app (.app (.val (opItePt hC hA)) (.app (.app (.app (.val T_op) v3) v2) .here))
        (.app v3 .here)) (.app (.app (.app (.val I) v2) v1) .here)).compile
  refine ⟨B, fun f g h hInjF hInjG hModF hModG ↦ ?_⟩
  let H := M.app (M.app (M.app B f) g) h
  obtain ⟨hMapF0, hInjF'⟩ := (X.isInj_iff X).mp hInjF
  obtain ⟨hMP_F, hRP_F⟩ := (X.isMap_iff X).mp hMapF0
  have hMapF := (X.mapsPoints_iff X).mp hMP_F
  have hResF := (X.respectsPointEq_iff X).mp hRP_F
  obtain ⟨hMapG0, hInjG'⟩ := (X.isInj_iff X).mp hInjG
  obtain ⟨hMP_G, hRP_G⟩ := (X.isMap_iff X).mp hMapG0
  have hMapG := (X.mapsPoints_iff X).mp hMP_G
  have hResG := (X.respectsPointEq_iff X).mp hRP_G
  have hModF' := (X.isModulusUniformCont_iff X).mp hModF
  have hModG' := (X.isModulusUniformCont_iff X).mp hModG
  have hInvG_map : X.IsMap X (M.app (M.app I g) h) := hI_map g h hInjG hModG
  have hInvG_res := (X.respectsPointEq_iff X).mp ((X.isMap_iff X).mp hInvG_map).2
  let P (x : M.carrier (.base ⇒ .base)) : M.carrier (.base ⇒ .base) :=
    M.app (M.app (M.app P_op f) g) x
  let T (x : M.carrier (.base ⇒ .base)) : M.natCarrier :=
    M.toNat (M.app (M.app (M.app T_op f) g) x)
  have hP_bin (x : M.carrier (.base ⇒ .base)) (n : M.natCarrier) : M.evalNat1 (P x) n ≤ 1 := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ n) with rfl | hpos
    · rw [opChainP_zero]
    · obtain ⟨r, hr⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hpos))
      rw [hr, add_comm 1 r]
      exact (opChainP_succ X hC hA E lenSeq ptNet hQF hI0 hE f g x r).1
  have hT_spec (x : M.carrier (.base ⇒ .base)) :
      T x ≤ 1 ∧ T x = if M.evalApp2 E (P x) = 0 then M.evalApp2 Rmin (P x) else 1 := by
    have hev : T x = if M.evalApp2 E (P x) = 0 then M.evalApp2 Rmin (P x) else 1 := by
      simp only [T, T_op, P, M.evalApp2_def, compile_lam3, eval_app, eval_val, eval_here, eval_v1,
        eval_v2, app_opIte01_b, M.toNat_ofNat]
      by_cases h0 : M.toNat (M.app E (M.app (M.app (M.app P_op f) g) x)) = 0 <;> simp [h0]
    refine ⟨?_, hev⟩; rw [hev]; split_ifs <;> [exact hRmin_le (P x); exact le_rfl]
  have hH_split (x : M.carrier (.base ⇒ .base)) :
      M.app H x = if T x = 0 then M.app (M.app (M.app I g) h) x else M.app f x := by
    dsimp only [H, B, T]
    rw [compile_lam4]
    simp only [eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3]
    split_ifs with ht
    · exact app_opItePt_of_eq_zero hC hA ht _ _
    · exact app_opItePt_of_ne_zero hC hA ht _ _
  -- Helper: pick `c^(k)` witnessing `ValidChainProp ... r (shift + k)` via `μ`
  have hextract_seq (x : M.carrier (.base ⇒ .base)) (r shift : M.natCarrier)
      (hall : ∀ m, ∃ c, ValidChainProp X hC hA lenSeq ptNet f g x r m c) :
      ∃ cSeq : M.carrier (.base ⇒ .base),
        ∀ k, ValidChainProp X hC hA lenSeq ptNet f g x r (shift + k) (M.evalNat1 cSeq k) := by
    let vCh := opValidChain X hC hA E lenSeq ptNet
    let cSeq : M.carrier (.base ⇒ .base) :=
      (lam hC <| .app (.val μ) (lam hC <| .app (.val (opNot01 hC hA))
        (.app (.app (.app (.app (.app (.app (.val vCh) (.val f)) (.val g)) (.val x))
          (.val (M.ofNat r))) (.app (.app (.val (opAdd hA)) (.val (M.ofNat shift))) v1))
          .here))).compile
    refine ⟨cSeq, fun k ↦ ?_⟩
    let predK : M.carrier (.base ⇒ .base) :=
      (lam hC <| .app (.val (opNot01 hC hA))
        (.app (.app (.app (.app (.app (.app (.val vCh) (.val f)) (.val g)) (.val x))
          (.val (M.ofNat r))) (.val (M.ofNat (shift + k)))) .here)).compile
    have hc_eq : M.evalNat1 cSeq k = M.evalApp2 μ predK := by
      conv_lhs => rw [M.evalNat1_def]
      simp only [cSeq, M.evalApp2_def, compile_lam, eval_app, eval_val]
      congr 2; refine M.ext_app fun c ↦ ?_
      simp only [predK, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1, app_opAdd]
    have hpred_iff (c : M.natCarrier) :
        M.evalNat1 predK c = 0 ↔ ValidChainProp X hC hA lenSeq ptNet f g x r (shift + k) c := by
      conv_lhs => rw [M.evalNat1_def]
      simp only [predK, compile_lam, eval_app, eval_val, eval_here]
      set vVal := M.toNat (M.app (M.app (M.app (M.app (M.app (M.app vCh f) g) x) (M.ofNat r))
        (M.ofNat (shift + k))) (M.ofNat c))
      rw [show M.app (M.app (M.app (M.app (M.app (M.app vCh f) g) x) (M.ofNat r))
          (M.ofNat (shift + k))) (M.ofNat c) = M.ofNat vVal from (M.ofNat_toNat _).symm,
        ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
      have hsp := opValidChain_spec X hC hA E lenSeq ptNet hQF hI0 hE f g x r (shift + k) c
      have hne_iff : vVal ≠ 0 ↔ vVal = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero hsp.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
      exact hne_iff.trans hsp.2
    obtain ⟨c₀, hc₀⟩ := hall (shift + k)
    rw [hc_eq]
    exact (hpred_iff _).mp (hμ predK ⟨c₀, (hpred_iff c₀).mpr hc₀⟩).1
  -- (P0b): `x₁ =_X x₂ → P x₁ = P x₂`
  have hP_congr {x₁ x₂ : M.carrier (.base ⇒ .base)} (hx₁ : X.IsPoint x₁) (hx₂ : X.IsPoint x₂)
      (heq : X.PointEq x₁ x₂) : P x₁ = P x₂ := by
    have himp {a b : M.carrier (.base ⇒ .base)} (ha : X.IsPoint a) (hb : X.IsPoint b)
        (hab : X.PointEq a b) (r : M.natCarrier)
        (hall : ∀ m, ∃ c, ValidChainProp X hC hA lenSeq ptNet f g a r m c) (m : M.natCarrier) :
        ∃ c, ValidChainProp X hC hA lenSeq ptNet f g b r m c := by
      obtain ⟨c, hBnd, hHd, hLnk⟩ := hall (m + 1)
      have hu0 : X.IsPoint (M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA c 0))))
          (M.ofNat (mUnpair2 (atPair hC hA c 0)))) := hWit'.1 _ _ (hBnd 0 zero_le)
      refine ⟨c, hBnd, X.distLtPow2_triangle (hMapG _ hu0) ha hb hHd
        ((X.pointEq_iff).mp hab (m + 1)), fun t ht ↦ X.distLtPow2_mono le_self_add (hLnk t ht)⟩
    refine M.ext_evalNat1 fun n ↦ ?_
    rcases eq_or_lt_of_le (zero_le : 0 ≤ n) with rfl | hpos
    · rw [opChainP_zero, opChainP_zero]
    · obtain ⟨r, hr⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hpos))
      rw [hr, add_comm 1 r]
      have hs₁ := opChainP_succ X hC hA E lenSeq ptNet hQF hI0 hE f g x₁ r
      have hs₂ := opChainP_succ X hC hA E lenSeq ptNet hQF hI0 hE f g x₂ r
      by_cases h1 : M.evalNat1 (P x₁) (r + 1) = 1
      · have h2 : M.evalNat1 (P x₂) (r + 1) = 1 :=
          hs₂.2.mpr (himp hx₁ hx₂ heq r (hs₁.2.mp h1))
        rw [h1, h2]
      · have h0₁ := eq_zero_of_le_one_of_ne_one hs₁.1 h1
        have h0₂ := eq_zero_of_le_one_of_ne_one hs₂.1
          (mt hs₂.2.mp fun hall ↦ h1 (hs₁.2.mpr (himp hx₂ hx₁ (X.pointEq_symm hx₁ hx₂ heq) r hall)))
        rw [h0₁, h0₂]
  -- (P1): `M.evalNat1 (P x) 1 = 1 ↔ ∃ y, X.IsPoint y ∧ X.PointEq (M.app g y) x`
  have hP_one {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) :
      M.evalNat1 (P x) 1 = 1 ↔ ∃ y, X.IsPoint y ∧ X.PointEq (M.app g y) x := by
    conv_lhs => rw [show M.evalNat1 (P x) 1 = M.evalNat1 (P x) (0 + 1) by rw [zero_add]]
    rw [(opChainP_succ X hC hA E lenSeq ptNet hQF hI0 hE f g x 0).2]
    constructor
    · intro hall
      obtain ⟨cSeq, hcSeq⟩ := hextract_seq x 0 0 hall
      let U₀ : M.carrier (.base ⇒ .base ⇒ .base) :=
        (lam hC <| .app (.app (.val (opChainPt hC hA ptNet)) (.app (.val cSeq) .here))
          (.val (M.ofNat 0))).compile
      have hU₀_app (k : M.natCarrier) : M.app U₀ (M.ofNat k) =
          M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA (M.evalNat1 cSeq k) 0))))
            (M.ofNat (mUnpair2 (atPair hC hA (M.evalNat1 cSeq k) 0))) := by
        simp only [U₀, compile_lam, eval_app, eval_val, eval_here, app_base_b cSeq,
          app_opChainPt hC hA ptNet hQF hI0, M.toNat_ofNat]
      have hU₀_pt (k : M.natCarrier) : X.IsPoint (M.app U₀ (M.ofNat k)) := by
        rw [hU₀_app]; exact hWit'.1 _ _ ((hcSeq k).1 0 le_rfl)
      obtain ⟨π, U₀', y, hmono, hU₀'_eq, hy, hT⟩ :=
        PaperLib.TypeStructure.CodedCSMS.exists_tendstoMetric_subseq_of_isCompact
          hRCA hEx' hCmp hU₀_pt
      refine ⟨y, hy, pointEq_of_seqCont_approx (hModG.isCont hMP_G).isSeqCont
        (fun k ↦ hU₀'_eq k ▸ hU₀_pt _) hy hx hT fun k ↦ ?_⟩
      rw [hU₀'_eq, hU₀_app]
      have hd := (hcSeq (M.evalNat1 π k)).2.1
      rw [zero_add] at hd
      exact X.distLtPow2_mono (id_le_of_strictMono hRCA hmono k) hd
    · rintro ⟨y, hy, hgy⟩ m
      set q₀ := M.evalNat1 h (m + 1)
      obtain ⟨i₀, hi₀_le, hi₀_d⟩ := hWit'.2 y hy q₀
      set c := mPair (mPair i₀ q₀) 0
      have hat0 : atPair hC hA c 0 = mPair i₀ q₀ :=
        (atPair_zero hC hA hQF hI0 c).trans (mUnpair1_mPair hI0 _ _)
      refine ⟨c, fun t ht ↦ ?_, ?_, fun t ht ↦ absurd ht (not_le_of_gt (lt_of_le_of_lt zero_le
        (ExpArith.lt_add_one t)))⟩
      · have ht0 : t = 0 := le_antisymm ht zero_le
        subst ht0; rw [hat0, mUnpair1_mPair hI0, mUnpair2_mPair hI0]; exact hi₀_le
      · rw [hat0, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
        exact X.distLtPow2_triangle (hMapG _ (hWit'.1 _ _ hi₀_le)) (hMapG y hy) hx
          (hModG' (m + 1) _ y (hWit'.1 _ _ hi₀_le) hy hi₀_d) ((X.pointEq_iff).mp hgy (m + 1))
  -- Core two-step convergence extractor for `r ≥ 1` at `g(y)`:
  -- given `∀ m, ∃ c, ValidChainProp ... (g y) r m c` with `1 ≤ r`, produces `cSeq` and a
  -- strictly increasing `σ` such that `u₁^(σ l)` converges to some `w ∈ X` with `f(w) =_X y`.
  have hextract_two {y : M.carrier (.base ⇒ .base)} (hy : X.IsPoint y) {r : M.natCarrier}
      (hr1 : 1 ≤ r) (shift : M.natCarrier)
      (hall : ∀ m, ∃ c, ValidChainProp X hC hA lenSeq ptNet f g (M.app g y) r m c) :
      ∃ (cSeq σ : M.carrier (.base ⇒ .base)) (w : M.carrier (.base ⇒ .base)),
        (∀ k, ValidChainProp X hC hA lenSeq ptNet f g (M.app g y) r (shift + k)
          (M.evalNat1 cSeq k)) ∧
        X.IsPoint w ∧ X.PointEq (M.app f w) y ∧
        ∀ m₀ : M.natCarrier, ∃ l : M.natCarrier,
          let cL := M.evalNat1 cSeq (M.evalNat1 σ l)
          X.DistLtPow2 (M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA cL 1))))
            (M.ofNat (mUnpair2 (atPair hC hA cL 1)))) w m₀ := by
    obtain ⟨cSeq, hcSeq⟩ := hextract_seq (M.app g y) r shift hall
    let U₀ : M.carrier (.base ⇒ .base ⇒ .base) :=
      (lam hC <| .app (.app (.val (opChainPt hC hA ptNet)) (.app (.val cSeq) .here))
        (.val (M.ofNat 0))).compile
    let U₁ : M.carrier (.base ⇒ .base ⇒ .base) :=
      (lam hC <| .app (.app (.val (opChainPt hC hA ptNet)) (.app (.val cSeq) .here))
        (.val (M.ofNat 1))).compile
    have hU₀_app (k : M.natCarrier) : M.app U₀ (M.ofNat k) =
        M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA (M.evalNat1 cSeq k) 0))))
          (M.ofNat (mUnpair2 (atPair hC hA (M.evalNat1 cSeq k) 0))) := by
      simp only [U₀, compile_lam, eval_app, eval_val, eval_here, app_base_b cSeq,
        app_opChainPt hC hA ptNet hQF hI0, M.toNat_ofNat]
    have hU₁_app (k : M.natCarrier) : M.app U₁ (M.ofNat k) =
        M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA (M.evalNat1 cSeq k) 1))))
          (M.ofNat (mUnpair2 (atPair hC hA (M.evalNat1 cSeq k) 1))) := by
      simp only [U₁, compile_lam, eval_app, eval_val, eval_here, app_base_b cSeq,
        app_opChainPt hC hA ptNet hQF hI0, M.toNat_ofNat]
    have hU₀_pt (k : M.natCarrier) : X.IsPoint (M.app U₀ (M.ofNat k)) := by
      rw [hU₀_app]; exact hWit'.1 _ _ ((hcSeq k).1 0 zero_le)
    have hU₁_pt (k : M.natCarrier) : X.IsPoint (M.app U₁ (M.ofNat k)) := by
      rw [hU₁_app]; exact hWit'.1 _ _ ((hcSeq k).1 1 hr1)
    obtain ⟨π₁, U₀', z₀, hmono₁, hU₀'_eq, hz₀, hT₀⟩ :=
      PaperLib.TypeStructure.CodedCSMS.exists_tendstoMetric_subseq_of_isCompact
        hRCA hEx' hCmp hU₀_pt
    have hgz₀ : X.PointEq (M.app g z₀) (M.app g y) :=
      pointEq_of_seqCont_approx (hModG.isCont hMP_G).isSeqCont
        (fun j ↦ hU₀'_eq j ▸ hU₀_pt _) hz₀ (hMapG y hy) hT₀ fun j ↦ by
        rw [hU₀'_eq, hU₀_app]
        exact X.distLtPow2_mono
          (le_trans (id_le_of_strictMono hRCA hmono₁ j) le_add_self)
          (hcSeq (M.evalNat1 π₁ j)).2.1
    have hz₀_eq_y : X.PointEq z₀ y := hInjG' z₀ y hz₀ hy hgz₀
    let V₁ : M.carrier (.base ⇒ .base ⇒ .base) :=
      M.app (M.app (combB hC .base .base (.base ⇒ .base)) U₁) π₁
    have hV₁_app (j : M.natCarrier) :
        M.app V₁ (M.ofNat j) = M.app U₁ (M.ofNat (M.evalNat1 π₁ j)) := by
      simp only [V₁, app_combB, app_base_b π₁, M.toNat_ofNat]
    have hV₁_pt (j : M.natCarrier) : X.IsPoint (M.app V₁ (M.ofNat j)) := by
      rw [hV₁_app]; exact hU₁_pt _
    obtain ⟨π₂, V₁', w, hmono₂, hV₁'_eq, hw, hT₁⟩ :=
      PaperLib.TypeStructure.CodedCSMS.exists_tendstoMetric_subseq_of_isCompact
        hRCA hEx' hCmp hV₁_pt
    let σ : M.carrier (.base ⇒ .base) := M.app (M.app (combB hC .base .base .base) π₁) π₂
    have hσ_ev (l : M.natCarrier) : M.evalNat1 σ l = M.evalNat1 π₁ (M.evalNat1 π₂ l) := by
      conv_lhs => rw [M.evalNat1_def]
      simp only [σ, app_combB, app_base_b π₂, app_base_b π₁, M.toNat_ofNat]
    have hfw_eq_y : X.PointEq (M.app f w) y := by
      refine X.pointEq_trans (hMapF w hw) hz₀ hy ?_ hz₀_eq_y
      rw [X.pointEq_iff]; intro m'
      obtain ⟨_, _, hSC_F⟩ := (X.isSeqCont_iff X).mp (hModF.isCont hMP_F).isSeqCont
      obtain ⟨Nf, hNf⟩ := hSC_F V₁' w (fun l ↦ (hV₁'_eq l).symm ▸ hV₁_pt _) hw hT₁ (m' + 1)
      obtain ⟨N₀, hN₀⟩ := (X.tendstoMetric_iff).mp hT₀ (m' + 2)
      set l := max Nf (max N₀ (m' + 2))
      set j := M.evalNat1 π₂ l
      have hj_ge_l : l ≤ j := id_le_of_strictMono hRCA hmono₂ l
      have hm2_le : m' + 2 ≤ l := le_trans (le_max_right N₀ (m' + 2)) (le_max_right Nf _)
      have h1 : X.DistLtPow2 (M.app f (M.app V₁' (M.ofNat l))) (M.app U₀' (M.ofNat j))
          (m' + 2) := by
        rw [hV₁'_eq, hV₁_app, hU₀'_eq, hU₁_app, hU₀_app]
        have hlnk := (hcSeq (M.evalNat1 π₁ j)).2.2 0 (by simpa only [zero_add] using hr1)
        have hm0 : ExpArith.modM (0 : M.natCarrier) 2 = 0 :=
          (ExpArith.divM_eq_and_modM_eq (q := 0) (r := 0) (by ring) ExpArith.two_pos).2
        dsimp only at hlnk
        rw [ite_eq_left hm0, zero_add] at hlnk
        exact X.distLtPow2_mono (le_trans hm2_le
          (le_trans hj_ge_l (le_trans (id_le_of_strictMono hRCA hmono₁ j) le_add_self))) hlnk
      have hm12 : (m' + 1) + 1 = m' + 2 := by ring
      have hfV_z₀ : X.DistLtPow2 (M.app f (M.app V₁' (M.ofNat l))) z₀ (m' + 1) :=
        X.distLtPow2_triangle (hMapF _ ((hV₁'_eq l).symm ▸ hV₁_pt _))
          ((hU₀'_eq j).symm ▸ hU₀_pt _) hz₀ (hm12.symm ▸ h1)
          (hm12.symm ▸ hN₀ j (le_trans (le_trans (le_max_left N₀ _) (le_max_right Nf _)) hj_ge_l))
      exact X.distLtPow2_triangle (hMapF w hw) (hMapF _ ((hV₁'_eq l).symm ▸ hV₁_pt _)) hz₀
        (X.distLtPow2_symm (hMapF _ ((hV₁'_eq l).symm ▸ hV₁_pt _)) (hMapF w hw)
          (hNf l (le_max_left Nf _))) hfV_z₀
    refine ⟨cSeq, σ, w, hcSeq, hw, hfw_eq_y, fun m₀ ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := (X.tendstoMetric_iff).mp hT₁ m₀
    refine ⟨N₁, ?_⟩
    have hd := hN₁ N₁ le_rfl
    rwa [hV₁'_eq, hV₁_app, ← hσ_ev, hU₁_app] at hd
  -- (Pg-shift): `P (g (f w)) (n + 2) = P w n` for all `w ∈ X` and all `n`
  have hP_shift {w : M.carrier (.base ⇒ .base)} (hw : X.IsPoint w) (n : M.natCarrier) :
      M.evalNat1 (P (M.app g (M.app f w))) (n + 2) = M.evalNat1 (P w) n := by
    have hfw : X.IsPoint (M.app f w) := hMapF w hw
    have hgfw : X.IsPoint (M.app g (M.app f w)) := hMapG _ hfw
    have hs_lhs := opChainP_succ X hC hA E lenSeq ptNet hQF hI0 hE f g (M.app g (M.app f w)) (n + 1)
    rw [show (n + 1) + 1 = n + 2 by ring] at hs_lhs
    have hmod_add_two (t : M.natCarrier) : ExpArith.modM (t + 2) 2 = ExpArith.modM t 2 := by
      obtain ⟨q, r, hqr, hr2⟩ := ExpArith.exists_div_mod_of_isigma0 hI0 (a := t) ExpArith.two_pos
      have ht_mod : ExpArith.modM t 2 = r := (ExpArith.divM_eq_and_modM_eq hqr hr2).2
      have hqr2 : t + 2 = 2 * (q + 1) + r := by rw [hqr]; ring
      exact (ExpArith.divM_eq_and_modM_eq hqr2 hr2).2.trans ht_mod.symm
    rcases eq_or_lt_of_le (zero_le : 0 ≤ n) with rfl | hpos
    · conv_rhs => rw [opChainP_zero]
      refine hs_lhs.2.mpr fun m ↦ ?_
      set q₀ := max (M.evalNat1 h (m + 1)) (m + 2)
      obtain ⟨i₀, hi₀_le, hi₀_d⟩ := hWit'.2 (M.app f w) hfw q₀
      obtain ⟨i₁, hi₁_le, hi₁_d⟩ := hWit'.2 w hw q₀
      set c := mPair (mPair i₀ q₀) (mPair (mPair i₁ q₀) 0)
      have hat0 : atPair hC hA c 0 = mPair i₀ q₀ :=
        (atPair_zero hC hA hQF hI0 c).trans (mUnpair1_mPair hI0 _ _)
      have hat1 : atPair hC hA c 1 = mPair i₁ q₀ := by
        rw [show (1 : M.natCarrier) = 0 + 1 by ring, atPair_succ hC hA hQF hI0,
          mUnpair2_mPair hI0, atPair_zero hC hA hQF hI0, mUnpair1_mPair hI0]
      have hu₀_pt := hWit'.1 _ _ hi₀_le; have hu₁_pt := hWit'.1 _ _ hi₁_le
      refine ⟨c, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
      · rw [zero_add] at ht
        rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | htpos
        · rw [hat0, mUnpair1_mPair hI0, mUnpair2_mPair hI0]; exact hi₀_le
        · have ht1 : t = 1 := le_antisymm ht (one_le_of_ne_zero (ne_of_gt htpos))
          subst ht1; rw [hat1, mUnpair1_mPair hI0, mUnpair2_mPair hI0]; exact hi₁_le
      · rw [hat0, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
        exact X.distLtPow2_mono le_self_add (hModG' (m + 1) _ (M.app f w) hu₀_pt hfw
          (X.distLtPow2_mono (le_max_left _ _) hi₀_d))
      · rw [zero_add] at ht
        have ht0 : t = 0 := by
          rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | htpos
          · rfl
          · exfalso
            exact not_lt_of_ge (le_trans (add_le_add_left (one_le_of_ne_zero (ne_of_gt htpos)) 1)
              ht) (ExpArith.lt_add_one 1)
        subst ht0; dsimp only; rw [zero_add, hat0, hat1]
        simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0]
        have hm0 : ExpArith.modM (0 : M.natCarrier) 2 = 0 :=
          (ExpArith.divM_eq_and_modM_eq (q := 0) (r := 0) (by ring) ExpArith.two_pos).2
        rw [ite_eq_left hm0]
        exact X.distLtPow2_triangle (hMapF _ hu₁_pt) hfw hu₀_pt
          (hModF' (m + 1) _ w hu₁_pt hw (X.distLtPow2_mono (le_max_left _ _) hi₁_d))
          (X.distLtPow2_symm hu₀_pt hfw
            (X.distLtPow2_mono (le_trans (le_self_add : m + 1 ≤ (m + 1) + 1)
              ((show (m + 1) + 1 = m + 2 by ring) ▸ le_max_right _ _)) hi₀_d))
    · obtain ⟨r, hr⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hpos))
      rw [hr, add_comm 1 r] at hs_lhs ⊢
      have hs_rhs := opChainP_succ X hC hA E lenSeq ptNet hQF hI0 hE f g w r
      have hiff : (∀ m, ∃ c, ValidChainProp X hC hA lenSeq ptNet f g (M.app g (M.app f w))
          (r + 1 + 1) m c) ↔
          (∀ m, ∃ c, ValidChainProp X hC hA lenSeq ptNet f g w r m c) := by
        constructor
        · intro hall m₀
          obtain ⟨cSeq, σ, w', hcSeq, hw', hfw', hclose⟩ :=
            hextract_two hfw (by rw [show r + 1 + 1 = 1 + (r + 1) by ring]; exact le_self_add)
              (m₀ + 2) hall
          have hw'_eq_w : X.PointEq w' w := hInjF' w' w hw' hw hfw'
          obtain ⟨l, hl⟩ := hclose (m₀ + 2)
          set cL := M.evalNat1 cSeq (M.evalNat1 σ l)
          set c' := mUnpair2 (mUnpair2 cL)
          have hat_shift (s : M.natCarrier) : atPair hC hA c' s = atPair hC hA cL (s + 2) := by
            dsimp only [c']
            rw [show s + 2 = (s + 1) + 1 by ring, atPair_succ hC hA hQF hI0 cL (s + 1),
              atPair_succ hC hA hQF hI0 (mUnpair2 cL) s]
          have hcL_v := hcSeq (M.evalNat1 σ l)
          refine ⟨c', fun s hs ↦ ?_, ?_, fun s hs ↦ ?_⟩
          · rw [hat_shift]; exact hcL_v.1 (s + 2) (by
              rw [show r + 1 + 1 = r + 2 by ring]; exact add_le_add_left hs 2)
          · rw [hat_shift 0, zero_add]
            set u₁ := M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA cL 1))))
              (M.ofNat (mUnpair2 (atPair hC hA cL 1)))
            set u₂ := M.app (M.app ptNet (M.ofNat (mUnpair1 (atPair hC hA cL 2))))
              (M.ofNat (mUnpair2 (atPair hC hA cL 2)))
            have hu₁_pt : X.IsPoint u₁ := hWit'.1 _ _ (hcL_v.1 1
              (by rw [show r + 1 + 1 = 1 + (r + 1) by ring]; exact le_self_add))
            have hu₂_pt : X.IsPoint u₂ := hWit'.1 _ _ (hcL_v.1 2
              (by rw [show r + 1 + 1 = 2 + r by ring]; exact le_self_add))
            have hlnk1 := hcL_v.2.2 1 (by
              rw [show (1 : M.natCarrier) + 1 = 2 by ring, show r + 1 + 1 = 2 + r by ring]
              exact le_self_add)
            have hm1_ne : ExpArith.modM (1 : M.natCarrier) 2 ≠ 0 := by
              rw [(ExpArith.divM_eq_and_modM_eq (q := 0) (r := 1) (by ring)
                (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)).2]
              exact one_ne_zero
            dsimp only at hlnk1
            rw [ite_eq_right hm1_ne, show (1 : M.natCarrier) + 1 = 2 by ring] at hlnk1
            have hm02 : (m₀ + 1) + 1 = m₀ + 2 := by ring
            have hu₁_w : X.DistLtPow2 u₁ w (m₀ + 1) :=
              X.distLtPow2_triangle hu₁_pt hw' hw (hm02.symm ▸ hl)
                (hm02.symm ▸ (X.pointEq_iff).mp hw'_eq_w (m₀ + 2))
            exact X.distLtPow2_triangle (hMapG u₂ hu₂_pt) hu₁_pt hw
              (X.distLtPow2_mono (le_trans (by rw [show m₀ + 2 = (m₀ + 1) + 1 by ring]
                                               exact le_self_add) le_self_add) hlnk1) hu₁_w
          · dsimp only
            rw [hat_shift s, hat_shift (s + 1), ← hmod_add_two s]
            have hlnk := hcL_v.2.2 (s + 2) (by
              rw [show (s + 2) + 1 = (s + 1) + 2 by ring, show r + 1 + 1 = r + 2 by ring]
              exact add_le_add_left hs 2)
            dsimp only at hlnk
            rw [show (s + 2) + 1 = (s + 1) + 2 by ring] at hlnk
            exact X.distLtPow2_mono (le_trans le_self_add le_self_add) hlnk
        · intro hall m
          obtain ⟨c', hc'_bnd, hc'_hd, hc'_lnk⟩ := hall (m + 1)
          set q₀ := max (M.evalNat1 h (m + 1)) (m + 2)
          obtain ⟨i₀, hi₀_le, hi₀_d⟩ := hWit'.2 (M.app f w) hfw q₀
          obtain ⟨i₁, hi₁_le, hi₁_d⟩ := hWit'.2 w hw q₀
          set c := mPair (mPair i₀ q₀) (mPair (mPair i₁ q₀) c')
          have hat0 : atPair hC hA c 0 = mPair i₀ q₀ :=
            (atPair_zero hC hA hQF hI0 c).trans (mUnpair1_mPair hI0 _ _)
          have hat1 : atPair hC hA c 1 = mPair i₁ q₀ := by
            rw [show (1 : M.natCarrier) = 0 + 1 by ring, atPair_succ hC hA hQF hI0,
              mUnpair2_mPair hI0, atPair_zero hC hA hQF hI0, mUnpair1_mPair hI0]
          have hat_add2 (s : M.natCarrier) : atPair hC hA c (s + 2) = atPair hC hA c' s := by
            dsimp only [c]
            rw [show s + 2 = (s + 1) + 1 by ring, atPair_succ hC hA hQF hI0 _ (s + 1),
              mUnpair2_mPair hI0, atPair_succ hC hA hQF hI0 _ s, mUnpair2_mPair hI0]
          have hu₀_pt := hWit'.1 _ _ hi₀_le; have hu₁_pt := hWit'.1 _ _ hi₁_le
          refine ⟨c, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
          · rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | htpos
            · rw [hat0, mUnpair1_mPair hI0, mUnpair2_mPair hI0]; exact hi₀_le
            · obtain ⟨t₁, ht₁⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt htpos))
              rcases eq_or_lt_of_le (zero_le : 0 ≤ t₁) with rfl | ht₁pos
              · rw [ht₁, add_zero, hat1, mUnpair1_mPair hI0, mUnpair2_mPair hI0]; exact hi₁_le
              · obtain ⟨s, hs⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt ht₁pos))
                have hts : t = s + 2 := by rw [ht₁, hs]; ring
                rw [hts] at ht ⊢; rw [hat_add2 s]
                have hsr : s ≤ r := by
                  by_contra hgt
                  have hge : r + 1 ≤ s := add_one_le_iff.mpr (not_le.mp hgt)
                  exact not_lt_of_ge ht (by
                    rw [show s + 2 = (s + 1) + 1 by ring]
                    exact lt_of_le_of_lt (add_le_add_left hge 1) (ExpArith.lt_add_one _))
                exact hc'_bnd s hsr
          · rw [hat0, mUnpair1_mPair hI0, mUnpair2_mPair hI0]
            exact X.distLtPow2_mono le_self_add (hModG' (m + 1) _ (M.app f w) hu₀_pt hfw
              (X.distLtPow2_mono (le_max_left _ _) hi₀_d))
          · dsimp only
            rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | htpos
            · rw [zero_add, hat0, hat1]
              simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0]
              have hm0 : ExpArith.modM (0 : M.natCarrier) 2 = 0 :=
                (ExpArith.divM_eq_and_modM_eq (q := 0) (r := 0) (by ring) ExpArith.two_pos).2
              rw [ite_eq_left hm0]
              exact X.distLtPow2_triangle (hMapF _ hu₁_pt) hfw hu₀_pt
                (hModF' (m + 1) _ w hu₁_pt hw (X.distLtPow2_mono (le_max_left _ _) hi₁_d))
                (X.distLtPow2_symm hu₀_pt hfw (X.distLtPow2_mono
                  (le_trans (by rw [show m + 2 = (m + 1) + 1 by ring]; exact le_self_add)
                    (le_max_right _ _)) hi₀_d))
            · obtain ⟨t₁, ht₁⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt htpos))
              rcases eq_or_lt_of_le (zero_le : 0 ≤ t₁) with rfl | ht₁pos
              · have ht1_eq : t = 1 := by rw [ht₁, add_zero]
                subst ht1_eq
                have hm1_ne : ExpArith.modM (1 : M.natCarrier) 2 ≠ 0 := by
                  rw [(ExpArith.divM_eq_and_modM_eq (q := 0) (r := 1) (by ring)
                    (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)).2]
                  exact one_ne_zero
                rw [ite_eq_right hm1_ne, show (1 : M.natCarrier) + 1 = 0 + 2 by ring,
                  hat_add2 0, hat1]
                simp only [mUnpair1_mPair hI0, mUnpair2_mPair hI0]
                have hv0_pt := hWit'.1 _ _ (hc'_bnd 0 zero_le)
                exact X.distLtPow2_triangle (hMapG _ hv0_pt) hw hu₁_pt hc'_hd
                  (X.distLtPow2_symm hu₁_pt hw (X.distLtPow2_mono
                    (le_trans (by rw [show m + 2 = (m + 1) + 1 by ring]; exact le_self_add)
                      (le_max_right _ _)) hi₁_d))
              · obtain ⟨s, hs⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt ht₁pos))
                have hts : t = s + 2 := by rw [ht₁, hs]; ring
                rw [hts] at ht ⊢
                rw [show (s + 2) + 1 = (s + 1) + 2 by ring, hat_add2 s, hat_add2 (s + 1),
                  hmod_add_two s]
                have hs1_le : s + 1 ≤ r := by
                  by_contra hgt
                  have hge : r + 1 ≤ s + 1 := add_one_le_iff.mpr (not_le.mp hgt)
                  exact not_lt_of_ge ht (by
                    rw [show (s + 2) + 1 = ((s + 1) + 1) + 1 by ring]
                    exact lt_of_le_of_lt (add_le_add_left hge 1) (ExpArith.lt_add_one _))
                exact X.distLtPow2_mono le_self_add (hc'_lnk s hs1_le)
      by_cases h1 : M.evalNat1 (P (M.app g (M.app f w))) (r + 1 + 2) = 1
      · rw [h1, hs_rhs.2.mpr (hiff.mp (hs_lhs.2.mp h1))]
      · rw [eq_zero_of_le_one_of_ne_one hs_lhs.1 h1,
          eq_zero_of_le_one_of_ne_one hs_rhs.1 (mt hs_rhs.2.mp (mt hiff.mpr (mt hs_lhs.2.mpr h1)))]
  -- (Pg2): `M.evalNat1 (P (g y)) 2 = 1 → ∃ w, X.IsPoint w ∧ X.PointEq (M.app f w) y`
  have hP_two_g {y : M.carrier (.base ⇒ .base)} (hy : X.IsPoint y)
      (h2 : M.evalNat1 (P (M.app g y)) 2 = 1) :
      ∃ w, X.IsPoint w ∧ X.PointEq (M.app f w) y := by
    rw [show (2 : M.natCarrier) = 1 + 1 by ring] at h2
    have hall := (opChainP_succ X hC hA E lenSeq ptNet hQF hI0 hE f g (M.app g y) 1).2.mp h2
    obtain ⟨_, _, w, _, hw, hfw, _⟩ := hextract_two hy le_rfl 0 hall
    exact ⟨w, hw, hfw⟩
  -- `T` congruence and shift `T (g (f w)) = T w`
  have hT_congr {x₁ x₂ : M.carrier (.base ⇒ .base)} (hx₁ : X.IsPoint x₁) (hx₂ : X.IsPoint x₂)
      (heq : X.PointEq x₁ x₂) : T x₁ = T x₂ := by
    rw [(hT_spec x₁).2, (hT_spec x₂).2, hP_congr hx₁ hx₂ heq]
  have hT_least {x : M.carrier (.base ⇒ .base)} {t₀ : M.natCarrier}
      (ht₀ : M.evalNat1 (P x) t₀ = 0) (hmin : ∀ s < t₀, M.evalNat1 (P x) s ≠ 0) :
      T x = ExpArith.modM t₀ 2 := by
    have hE0 : M.evalApp2 E (P x) = 0 := (hE.2 (P x)).mpr ⟨t₀, ht₀⟩
    rw [(hT_spec x).2, ite_eq_left hE0]
    have hpar := hRmin_spec (P x) t₀ t₀ le_rfl ht₀ hmin
    have hlt2 : M.evalApp2 Rmin (P x) < 2 :=
      lt_of_le_of_lt (hRmin_le (P x))
        (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)
    rwa [(ExpArith.divM_eq_and_modM_eq (q := 0) (r := M.evalApp2 Rmin (P x)) (by ring) hlt2).2]
      at hpar
  have hT_shift {w : M.carrier (.base ⇒ .base)} (hw : X.IsPoint w) :
      T (M.app g (M.app f w)) = T w := by
    have hfw := hMapF w hw; have hgfw := hMapG _ hfw
    have hP0_gfw : M.evalNat1 (P (M.app g (M.app f w))) 0 = 1 := opChainP_zero _ _ _ _ _ _ _ _ _
    have hP1_gfw : M.evalNat1 (P (M.app g (M.app f w))) 1 = 1 :=
      (hP_one hgfw).mpr ⟨M.app f w, hfw, X.pointEq_refl hgfw⟩
    by_cases hex : ∃ t, M.evalNat1 (P w) t = 0
    · obtain ⟨t, ht⟩ := hex
      set t₀ := M.evalApp2 μ (P w)
      obtain ⟨ht₀, hmin₀⟩ := hμ (P w) ⟨t, ht⟩
      have ht₂ : M.evalNat1 (P (M.app g (M.app f w))) (t₀ + 2) = 0 :=
        (hP_shift hw t₀).trans ht₀
      have hmin₂ : ∀ s < t₀ + 2, M.evalNat1 (P (M.app g (M.app f w))) s ≠ 0 := fun s hs ↦ by
        rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hspos
        · rw [hP0_gfw]; exact one_ne_zero
        · obtain ⟨s₁, hs₁⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hspos))
          rcases eq_or_lt_of_le (zero_le : 0 ≤ s₁) with rfl | hs₁pos
          · rw [hs₁, add_zero, hP1_gfw]; exact one_ne_zero
          · obtain ⟨u, hu⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hs₁pos))
            have hsu : s = u + 2 := by rw [hs₁, hu]; ring
            rw [hsu] at hs ⊢; rw [hP_shift hw u]
            have hut₀ : u < t₀ := not_le.mp fun hge ↦ not_le_of_gt hs (add_le_add_left hge 2)
            exact hmin₀ u hut₀
      obtain ⟨q, r, hqr, hr2⟩ := ExpArith.exists_div_mod_of_isigma0 hI0 (a := t₀) ExpArith.two_pos
      have hm_t₀ : ExpArith.modM t₀ 2 = r := (ExpArith.divM_eq_and_modM_eq hqr hr2).2
      have hm_t₂ : ExpArith.modM (t₀ + 2) 2 = r :=
        (ExpArith.divM_eq_and_modM_eq (q := q + 1) (r := r) (by rw [hqr]; ring) hr2).2
      rw [hT_least ht₂ hmin₂, hT_least ht₀ hmin₀, hm_t₂, hm_t₀]
    · have hex_gfw : ¬ ∃ s, M.evalNat1 (P (M.app g (M.app f w))) s = 0 := by
        rintro ⟨s, hs0⟩
        rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hspos
        · exact one_ne_zero (hP0_gfw.symm.trans hs0)
        · obtain ⟨s₁, hs₁⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hspos))
          rcases eq_or_lt_of_le (zero_le : 0 ≤ s₁) with rfl | hs₁pos
          · rw [hs₁, add_zero] at hs0; exact one_ne_zero (hP1_gfw.symm.trans hs0)
          · obtain ⟨u, hu⟩ := exists_add_of_le (one_le_of_ne_zero (ne_of_gt hs₁pos))
            have hsu : s = u + 2 := by rw [hs₁, hu]; ring
            rw [hsu, hP_shift hw u] at hs0; exact hex ⟨u, hs0⟩
      rw [(hT_spec _).2, ite_eq_right (mt (hE.2 _).mp hex_gfw), (hT_spec w).2,
        ite_eq_right (mt (hE.2 _).mp hex)]
  -- If `T x = 0` for `x ∈ X`, then `g(H(x)) =_X x`
  have hT0_inv {x : M.carrier (.base ⇒ .base)} (hx : X.IsPoint x) (hT0 : T x = 0) :
      X.PointEq (M.app g (M.app H x)) x := by
    have hE0 : M.evalApp2 E (P x) = 0 := by
      by_contra hEnz; rw [(hT_spec x).2, ite_eq_right hEnz] at hT0; exact one_ne_zero hT0
    obtain ⟨t, ht⟩ := (hE.2 (P x)).mp hE0
    set t₀ := M.evalApp2 μ (P x)
    obtain ⟨ht₀, hmin₀⟩ := hμ (P x) ⟨t, ht⟩
    have ht₀_mod : ExpArith.modM t₀ 2 = 0 := (hT_least ht₀ hmin₀).symm.trans hT0
    have ht₀_ne0 : t₀ ≠ 0 := fun h0 ↦
      one_ne_zero ((opChainP_zero X hC hA E lenSeq ptNet f g x).symm.trans (h0 ▸ ht₀))
    have ht₀_ne1 : t₀ ≠ 1 := fun h1 ↦ by
      have hm1 : ExpArith.modM (1 : M.natCarrier) 2 = 1 :=
        (ExpArith.divM_eq_and_modM_eq (q := 0) (r := 1) (by ring)
          (by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1)).2
      exact one_ne_zero (hm1.symm.trans (h1 ▸ ht₀_mod))
    have h1_lt : 1 < t₀ := lt_of_le_of_ne (one_le_of_ne_zero ht₀_ne0) ht₀_ne1.symm
    have hP1 : M.evalNat1 (P x) 1 = 1 := eq_one_of_le_one_of_ne_zero (hP_bin x 1) (hmin₀ 1 h1_lt)
    rw [hH_split x, ite_eq_left hT0]
    exact (hI_sel g h hMP_G hModG).2 x hx ((hP_one hx).mp hP1)
  -- `X.IsMap X H`
  have hH_pt (x : M.carrier (.base ⇒ .base)) (hx : X.IsPoint x) : X.IsPoint (M.app H x) := by
    rw [hH_split x]; split_ifs <;> [exact hI_pt g h x hx; exact hMapF x hx]
  have hH_map : X.IsMap X H :=
    (X.isMap_iff X).mpr ⟨(X.mapsPoints_iff X).mpr hH_pt,
      (X.respectsPointEq_iff X).mpr fun x₁ x₂ hx₁ hx₂ hx₁₂ ↦ by
        rw [hH_split x₁, hH_split x₂, hT_congr hx₁ hx₂ hx₁₂]
        split_ifs <;> [exact hInvG_res x₁ x₂ hx₁ hx₂ hx₁₂; exact hResF x₁ x₂ hx₁ hx₂ hx₁₂]⟩
  -- Disjunctive equation
  have hH_disj (x : M.carrier (.base ⇒ .base)) (hx : X.IsPoint x) :
      X.PointEq (M.app H x) (M.app f x) ∨ X.PointEq (M.app g (M.app H x)) x := by
    by_cases hT0 : T x = 0
    · exact Or.inr (hT0_inv hx hT0)
    · rw [hH_split x, ite_eq_right hT0]; exact Or.inl (X.pointEq_refl (hMapF x hx))
  -- Injectivity of `H`
  have hH_inj : X.IsInj X H := by
    refine (X.isInj_iff X).mpr ⟨hH_map, fun x₁ x₂ hx₁ hx₂ hHx ↦ ?_⟩
    by_cases h1 : T x₁ = 0 <;> by_cases h2 : T x₂ = 0
    · have hg1 := hT0_inv hx₁ h1; have hg2 := hT0_inv hx₂ h2
      have hgh12 := hResG _ _ (hH_pt x₁ hx₁) (hH_pt x₂ hx₂) hHx
      exact X.pointEq_trans hx₁ (hMapG _ (hH_pt x₁ hx₁)) hx₂
        (X.pointEq_symm (hMapG _ (hH_pt x₁ hx₁)) hx₁ hg1)
        (X.pointEq_trans (hMapG _ (hH_pt x₁ hx₁)) (hMapG _ (hH_pt x₂ hx₂)) hx₂ hgh12 hg2)
    · exfalso
      have hH2 : M.app H x₂ = M.app f x₂ := by rw [hH_split x₂, ite_eq_right h2]
      have hg1 := hT0_inv hx₁ h1
      have hgf_eq : X.PointEq (M.app g (M.app f x₂)) x₁ :=
        X.pointEq_trans (hMapG _ (hMapF x₂ hx₂)) (hMapG _ (hH_pt x₁ hx₁)) hx₁
          (hResG _ _ (hMapF x₂ hx₂) (hH_pt x₁ hx₁)
            (X.pointEq_symm (hH_pt x₁ hx₁) (hMapF x₂ hx₂) (hH2 ▸ hHx))) hg1
      have hT2_eq : T x₂ = T x₁ :=
        (hT_shift hx₂).symm.trans (hT_congr (hMapG _ (hMapF x₂ hx₂)) hx₁ hgf_eq)
      exact h2 (hT2_eq.trans h1)
    · exfalso
      have hH1 : M.app H x₁ = M.app f x₁ := by rw [hH_split x₁, ite_eq_right h1]
      have hg2 := hT0_inv hx₂ h2
      have hgf_eq : X.PointEq (M.app g (M.app f x₁)) x₂ :=
        X.pointEq_trans (hMapG _ (hMapF x₁ hx₁)) (hMapG _ (hH_pt x₂ hx₂)) hx₂
          (hResG _ _ (hMapF x₁ hx₁) (hH_pt x₂ hx₂) (hH1 ▸ hHx)) hg2
      have hT1_eq : T x₁ = T x₂ :=
        (hT_shift hx₁).symm.trans (hT_congr (hMapG _ (hMapF x₁ hx₁)) hx₂ hgf_eq)
      exact h1 (hT1_eq.trans h2)
    · rw [hH_split x₁, ite_eq_right h1, hH_split x₂, ite_eq_right h2] at hHx
      exact hInjF' x₁ x₂ hx₁ hx₂ hHx
  -- Surjectivity of `H`
  have hH_surj : X.IsSurj X H := by
    refine (X.isSurj_iff X).mpr ⟨hH_map, fun y hy ↦ ?_⟩
    have hgy : X.IsPoint (M.app g y) := hMapG y hy
    by_cases hT0 : T (M.app g y) = 0
    · refine ⟨M.app g y, hgy, ?_⟩
      rw [hH_split (M.app g y), ite_eq_left hT0]
      exact hI_sel.pointEq_of_isInj hInjG hModG hy
    · have hT1 : T (M.app g y) = 1 := eq_one_of_le_one_of_ne_zero (hT_spec _).1 hT0
      have hP2 : M.evalNat1 (P (M.app g y)) 2 = 1 := by
        by_contra hP2_ne
        have hP2_0 := eq_zero_of_le_one_of_ne_one (hP_bin _ 2) hP2_ne
        have hP0_1 : M.evalNat1 (P (M.app g y)) 0 = 1 := opChainP_zero _ _ _ _ _ _ _ _ _
        have hP1_1 : M.evalNat1 (P (M.app g y)) 1 = 1 :=
          (hP_one hgy).mpr ⟨y, hy, X.pointEq_refl hgy⟩
        have hmin2 : ∀ s < 2, M.evalNat1 (P (M.app g y)) s ≠ 0 := fun s hs ↦ by
          rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hspos
          · rw [hP0_1]; exact one_ne_zero
          · have hs1 : s = 1 := le_antisymm
              (lt_add_one_iff.mp (by rwa [← one_add_one_eq_two] at hs))
              (one_le_of_ne_zero (ne_of_gt hspos))
            rw [hs1, hP1_1]; exact one_ne_zero
        have hm2 : ExpArith.modM (2 : M.natCarrier) 2 = 0 :=
          (ExpArith.divM_eq_and_modM_eq (q := 1) (r := 0) (by ring) ExpArith.two_pos).2
        exact one_ne_zero (hT1.symm.trans ((hT_least hP2_0 hmin2).trans hm2))
      obtain ⟨w, hw, hfw_y⟩ := hP_two_g hy hP2
      have hTw : T w = 1 := by
        rw [← hT_shift hw]
        exact (hT_congr (hMapG _ (hMapF w hw)) hgy (hResG _ y (hMapF w hw) hy hfw_y)).trans hT1
      refine ⟨w, hw, ?_⟩
      rw [hH_split w, ite_eq_right (hTw ▸ one_ne_zero)]
      exact hfw_y
  exact ⟨(X.isBij_iff X).mpr ⟨hH_inj, hH_surj⟩, hH_disj⟩

end Papers.arxiv_2303_05355
