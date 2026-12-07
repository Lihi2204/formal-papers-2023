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

public import PaperLib.Logic.ReverseMathematics.CanonicalCodedSpaces
public import PaperLib.Logic.ReverseMathematics.CodedCompactness
public import Papers.arxiv_2303_05355.OmniscienceRealizers

import Mathlib.Data.List.TFAE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Discontinuity Equivalence and Range Characteristic Functionals on Compact Metric Spaces

This module formalizes Proposition 6.1 and Lemmas 6.2–6.3 of Jeffry L. Hirst and Carl Mummert,
*Banach's theorem in higher order reverse mathematics*
(`main.tex`, `arXiv:2303.05355v2`), over Kohlenbach's base system
$\mathsf{RCA}_0^\omega$:

1. **Discontinuity equivalence (`modelsExists2_tfae_discontinuous`, Proposition 6.1 /
   `\label{K3.7}`)**: over $\mathsf{RCA}_0^\omega$, Kleene's $(\exists^2)$ is equivalent to the
   existence of a sequentially discontinuous functional and to the existence of an
   $\varepsilon$-$\delta$ discontinuous functional.
2. **Range characteristic functionals (`IsRangeCharFunctional`,
   `exists_rangeCharFunctional_of_modelsExists2`, `modelsExists2_tfae_rangeCharFunctional`,
   Lemmas 6.2–6.3 / `\label{0628A}`)**: over $\mathsf{RCA}_0^\omega$,
   Kleene's $(\exists^2)$ is equivalent both to the existence of a range characteristic functional
   $R(f, h)$ for uniformly continuous self-maps on every compact coded complete separable metric
   space $X$, and to the special case $X = 2^{\mathbb{N}}$.
-/

@[expose] public section

open scoped SimpleType

namespace Papers.arxiv_2303_05355

open TypeStructure
open TypeStructure.CombTerm (lam compile_lam compile_lam2 compile_lam3 eval_lam eval_app eval_val
  eval_here eval_v1 eval_v2 eval_v3 eval_v4 v1 v2 v3 v4)
open ExpArith (add_one_le_iff)

/-! ### 1. Combinator, Conditional, and Metric Indicator Helpers -/

section Helpers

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

private theorem app_opIte01_b {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (c a b : M.carrier .base) [Decidable (M.toNat c = 0)] :
    M.app (M.app (M.app (opIte01 hC hA) c) a) b =
      M.ofNat (if M.toNat c = 0 then M.toNat b else M.toNat a) := by
  conv_lhs => rw [← M.ofNat_toNat c, ← M.ofNat_toNat a, ← M.ofNat_toNat b]
  split_ifs with hc <;> [rw [hc, app_opIte01_zero]; exact app_opIte01_of_ne_zero hC hA hc _ _]

private theorem compile_lam4 {M : TypeStructure} (hC : M.HasCombinators)
    {σ₀ σ₁ σ₂ σ₃ τ : SimpleType} (t : CombTerm M [σ₃, σ₂, σ₁, σ₀] τ)
    (a : M.carrier σ₀) (b : M.carrier σ₁) (c : M.carrier σ₂) (d : M.carrier σ₃) :
    M.app (M.app (M.app (M.app ((((t.lam hC).lam hC).lam hC).lam hC).compile a) b) c) d =
      t.eval (d, c, b, a, PUnit.unit) := by
  rw [compile_lam3, eval_lam]

/-- Point-level conditional combinator returning `p` when `M.toNat c ≠ 0` and `q` when
`M.toNat c = 0`. -/
noncomputable def opItePt {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps) :
    M.carrier (.base ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
  (lam hC <| lam hC <| lam hC <| lam hC <|
    .app (.app (.app (.val (opIte01 hC hA)) v3) (.app v2 .here)) (.app v1 .here)).compile

theorem app_opItePt_of_ne_zero {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    {c : M.carrier .base} (hc : M.toNat c ≠ 0) (p q : M.carrier (.base ⇒ .base)) :
    M.app (M.app (M.app (opItePt hC hA) c) p) q = p := by
  classical
  refine M.ext_evalNat1 fun k ↦ ?_
  conv_lhs => rw [M.evalNat1_def, opItePt, compile_lam4]
  simp only [eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3, app_base_b p,
    app_base_b q, app_opIte01_b, M.toNat_ofNat]
  exact ite_eq_right hc

theorem app_opItePt_of_eq_zero {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    {c : M.carrier .base} (hc : M.toNat c = 0) (p q : M.carrier (.base ⇒ .base)) :
    M.app (M.app (M.app (opItePt hC hA) c) p) q = q := by
  classical
  refine M.ext_evalNat1 fun k ↦ ?_
  conv_lhs => rw [M.evalNat1_def, opItePt, compile_lam4]
  simp only [eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3, app_base_b p,
    app_base_b q, app_opIte01_b, M.toNat_ofNat]
  exact ite_eq_left hc

/-- Strictly increasing functions in a model of $\mathsf{RCA}_0^\omega$ satisfy $k \le \pi(k)$. -/
theorem id_le_of_strictMono {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {π : M.carrier (.base ⇒ .base)}
    (hmono : ∀ k : M.natCarrier, M.evalNat1 π k < M.evalNat1 π (k + 1))
    (k : M.natCarrier) : k ≤ M.evalNat1 π k := by
  classical
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  let p := (lam hC <| .app (.app (.val (opLeInd hA)) .here) (.app (.val π) .here)).compile
  have hp (t : M.natCarrier) : M.evalNat1 p t = if t ≤ M.evalNat1 π t then 1 else 0 := by
    conv_lhs => rw [M.evalNat1_def]
    simp only [p, compile_lam, eval_app, eval_val, eval_here, app_base_b π, app_opLeInd_b,
      M.toNat_ofNat]
  refine hQF.ind_bool hC hA p (fun t ↦ by rw [hp]; split_ifs <;> simp [zero_le])
    (fun t ↦ t ≤ M.evalNat1 π t) (fun t ↦ by rw [hp]; split_ifs with h <;> simp [h])
    zero_le (fun t ih ↦ add_one_le_iff.mpr (lt_of_le_of_lt ih (hmono t))) k

/-- Boolean indicator in `M` for `X.DistLtPow2 u v m`, constructed from a Kleene $(\exists^2)$
functional `E`. -/
noncomputable def opDistLtPow2Bool {M : TypeStructure} (X : CodedCSMS M)
    (hC : M.HasCombinators) (hA : M.HasArithOps) (E : M.carrier ((.base ⇒ .base) ⇒ .base)) :
    M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base ⇒ .base) :=
  (lam hC <| lam hC <| lam hC <| .app (.val (opNot01 hC hA))
    (.app (.val E) (.app (.app (.app (.val (X.opDistLtPow2Wit hC hA)) v2) v1) .here))).compile

theorem opDistLtPow2Bool_spec {M : TypeStructure} (X : CodedCSMS M)
    (hC : M.HasCombinators) (hA : M.HasArithOps) {E : M.carrier ((.base ⇒ .base) ⇒ .base)}
    (hE : M.IsKleeneExists2On E) (u v : M.carrier (.base ⇒ .base)) (m : M.natCarrier) :
    M.toNat (M.app (M.app (M.app (opDistLtPow2Bool X hC hA E) u) v) (M.ofNat m)) ≤ 1 ∧
      (M.toNat (M.app (M.app (M.app (opDistLtPow2Bool X hC hA E) u) v) (M.ofNat m)) = 1 ↔
        X.DistLtPow2 u v m) := by
  let wSeq := M.app (M.app (M.app (X.opDistLtPow2Wit hC hA) u) v) (M.ofNat m)
  have hev : M.toNat (M.app (M.app (M.app (opDistLtPow2Bool X hC hA E) u) v) (M.ofNat m)) =
      M.evalNat1 (opNot01 hC hA) (M.evalApp2 E wSeq) := by
    simp only [opDistLtPow2Bool, compile_lam3, eval_app, eval_val, eval_here, eval_v1, eval_v2]
    rw [← M.ofNat_toNat (M.app E wSeq), ← M.evalNat1_def, ← M.evalApp2_def]
  rw [hev]
  refine ⟨evalNat1_opNot01_le hC hA _, (evalNat1_opNot01_eq_one_iff hC hA _).trans ?_⟩
  rw [hE.2 wSeq, X.distLtPow2_iff]
  exact exists_congr fun k ↦ X.evalNat1_opDistLtPow2Wit_eq_zero_iff hC hA u v m k

theorem pointEq_of_seqCont_approx {M : TypeStructure} {X Y : CodedCSMS M}
    {f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base))}
    {P : M.carrier (.base ⇒ .base ⇒ .base)} {x y : M.carrier (.base ⇒ .base)}
    (hSeq : X.IsSeqCont Y f) (hP : ∀ m, X.IsPoint (M.app P (M.ofNat m))) (hx : X.IsPoint x)
    (hy : Y.IsPoint y) (hT : X.TendstoMetric P x)
    (happ : ∀ m, Y.DistLtPow2 (M.app f (M.app P (M.ofNat m))) y m) :
    Y.PointEq (M.app f x) y := by
  obtain ⟨hMap0, _, hSC⟩ := (X.isSeqCont_iff Y).mp hSeq
  have hMap := (X.mapsPoints_iff Y).mp hMap0
  rw [Y.pointEq_iff]; intro r
  obtain ⟨N, hN⟩ := hSC P x hP hx hT (r + 1)
  set m := max N (r + 1)
  exact Y.distLtPow2_triangle (hMap x hx) (hMap _ (hP m)) hy
    (Y.distLtPow2_symm (hMap _ (hP m)) (hMap x hx) (hN m (le_max_left _ _)))
    (Y.distLtPow2_mono (le_max_right N (r + 1)) (happ m))

end Helpers

/-! ### 2. Proposition 6.1: Kohlenbach's Discontinuity Equivalence -/

/-- **Proposition 6.1** (`\label{K3.7}`, Kohlenbach Proposition 3.7): over $\mathsf{RCA}_0^\omega$,
the following are equivalent:
1. Kleene's $(\exists^2)$;
2. there exists a type-$2$ functional that is not everywhere sequentially continuous;
3. there exists a type-$2$ functional that is not everywhere $\varepsilon$-$\delta$ continuous. -/
theorem modelsExists2_tfae_discontinuous {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    List.TFAE [M.ModelsExists2,
      ∃ C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), ¬ M.IsSeqCont C,
      ∃ C : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)), ¬ M.IsEpsDeltaCont C] :=
  hRCA.modelsExists2_tfae_discontinuous

/-! ### 3. Lemmas 6.2 & 6.3: Range Functionals -/

/-- Specification of a range characteristic functional $R$ on a coded metric space $X$: whenever
$f : X \to X$ maps points of $X$ into $X$ with modulus of uniform continuity $h$, $R(f, h)(y)$
takes values in $\{0, 1\}$ on points $y \in X$ and equals $1$ iff $y$ lies in the range of $f$. -/
def IsRangeCharFunctional {M : TypeStructure} (X : CodedCSMS M)
    (R : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base)) : Prop :=
  ∀ (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
    (h : M.carrier (.base ⇒ .base)),
    X.MapsPoints X f → X.IsModulusUniformCont X f h →
    ∀ y : M.carrier (.base ⇒ .base), X.IsPoint y →
      M.toNat (M.app (M.app (M.app R f) h) y) ≤ 1 ∧
      (M.toNat (M.app (M.app (M.app R f) h) y) = 1 ↔
        ∃ x : M.carrier (.base ⇒ .base), X.IsPoint x ∧ X.PointEq (M.app f x) y)

/-- Explicit range characteristic functional $R(f, h)(y)$ constructed from a compactness witness
`(lenSeq, ptNet)` and a Kleene $(\exists^2)$ functional `E`. -/
noncomputable def rangeCharOp {M : TypeStructure} (X : CodedCSMS M)
    (hC : M.HasCombinators) (hA : M.HasArithOps) (E : M.carrier ((.base ⇒ .base) ⇒ .base))
    (lenSeq : M.carrier (.base ⇒ .base)) (ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)) :
    M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base) :=
  let hm1 : CombTerm M [.base, .base, .base ⇒ .base, .base ⇒ .base,
      (.base ⇒ .base) ⇒ (.base ⇒ .base)] .base :=
    .app v3 (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 1)))
  let netPt : CombTerm M [.base, .base, .base ⇒ .base, .base ⇒ .base,
      (.base ⇒ .base) ⇒ (.base ⇒ .base)] (.base ⇒ .base) :=
    .app (.app (.val ptNet) .here) hm1
  let missAtI : CombTerm M [.base, .base ⇒ .base, .base ⇒ .base,
      (.base ⇒ .base) ⇒ (.base ⇒ .base)] (.base ⇒ .base) :=
    lam hC <| .app (.val (opNot01 hC hA))
      (.app (.app (.app (.val (opDistLtPow2Bool X hC hA E)) (.app v4 netPt)) v2) v1)
  let hitAtM : CombTerm M [.base, .base ⇒ .base, .base ⇒ .base,
      (.base ⇒ .base) ⇒ (.base ⇒ .base)] .base :=
    .app (.app (.val (opBddEx hC hA)) missAtI)
      (.app (.val lenSeq) (.app v2 (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))))
  (lam hC <| lam hC <| lam hC <| .app (.val E) (lam hC hitAtM)).compile

/-- Verification of `rangeCharOp` for any explicit compactness witness `(lenSeq, ptNet)` and
Kleene $(\exists^2)$ functional `E`. -/
theorem rangeCharOp_spec {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {E : M.carrier ((.base ⇒ .base) ⇒ .base)} (hE : M.IsKleeneExists2On E)
    {X : CodedCSMS M} {lenSeq : M.carrier (.base ⇒ .base)}
    {ptNet : M.carrier (.base ⇒ .base ⇒ .base ⇒ .base)} (hWit : X.IsCompactWitness lenSeq ptNet) :
    let R := rangeCharOp X hRCA.1 hRCA.2.1 E lenSeq ptNet
    (∀ f h y, M.toNat (M.app (M.app (M.app R f) h) y) ≤ 1) ∧ IsRangeCharFunctional X R := by
  classical
  intro R
  let hC := hRCA.1
  let hA := hRCA.2.1
  have hQF := hRCA.2.2.1
  have hEx : M.ModelsExists2 := ⟨E, hE⟩
  have hCmp : X.IsCompact := (X.isCompact_iff).mpr ⟨lenSeq, ptNet, hWit⟩
  have hWit' := (X.isCompactWitness_iff).mp hWit
  have hR_raw (f : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base)))
      (h y : M.carrier (.base ⇒ .base)) :
      M.toNat (M.app (M.app (M.app R f) h) y) ≤ 1 ∧
        (M.toNat (M.app (M.app (M.app R f) h) y) = 1 ↔
          ∀ m : M.natCarrier, ∃ i ≤ M.evalNat1 lenSeq (M.evalNat1 h (m + 1)),
            X.DistLtPow2 (M.app f (M.app (M.app ptNet (M.ofNat i))
              (M.ofNat (M.evalNat1 h (m + 1))))) y m) := by
    let hitSeq : M.carrier (.base ⇒ .base) :=
      (lam hC <| .app (.app (.val (opBddEx hC hA)) (lam hC <| .app (.val (opNot01 hC hA))
        (.app (.app (.app (.val (opDistLtPow2Bool X hC hA E))
          (.app (.val f) (.app (.app (.val ptNet) .here)
            (.app (.val h) (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 1)))))))
          (.val y)) v1)))
        (.app (.val lenSeq)
          (.app (.val h) (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))))).compile
    have happ_eq : M.app (M.app (M.app R f) h) y = M.app E hitSeq := by
      simp only [R, rangeCharOp, compile_lam3, eval_app, eval_val]
      congr 1; refine M.ext_app fun m ↦ ?_
      simp only [hitSeq, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v2]
      congr 2; refine M.ext_app fun i ↦ ?_
      simp only [eval_lam, eval_app, eval_val, eval_here, eval_v1, eval_v2, eval_v3, eval_v4]
    rw [happ_eq, ← M.evalApp2_def]
    refine ⟨hE.1 hitSeq, ?_⟩
    rw [show (M.evalApp2 E hitSeq = 1) ↔ M.evalApp2 E hitSeq ≠ 0 from
      ⟨fun h1 ↦ h1 ▸ one_ne_zero, eq_one_of_le_one_of_ne_zero (hE.1 hitSeq)⟩,
      ne_eq, hE.2 hitSeq]; push Not
    refine forall_congr' fun m ↦ ?_
    let missM : M.carrier (.base ⇒ .base) :=
      (lam hC <| .app (.val (opNot01 hC hA))
        (.app (.app (.app (.val (opDistLtPow2Bool X hC hA E))
          (.app (.val f) (.app (.app (.val ptNet) .here)
            (.val (M.ofNat (M.evalNat1 h (m + 1)))))))
          (.val y)) (.val (M.ofNat m)))).compile
    have hmiss_ev (i : M.natCarrier) : M.evalNat1 missM i = 0 ↔
        X.DistLtPow2 (M.app f (M.app (M.app ptNet (M.ofNat i))
          (M.ofNat (M.evalNat1 h (m + 1))))) y m := by
      conv_lhs => rw [M.evalNat1_def]
      simp only [missM, compile_lam, eval_app, eval_val, eval_here]
      set dVal := M.toNat (M.app (M.app (M.app (opDistLtPow2Bool X hC hA E)
        (M.app f (M.app (M.app ptNet (M.ofNat i)) (M.ofNat (M.evalNat1 h (m + 1)))))) y)
        (M.ofNat m))
      rw [show M.app (M.app (M.app (opDistLtPow2Bool X hC hA E) _) _) _ = M.ofNat dVal from
          (M.ofNat_toNat _).symm, ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
      have hsp := opDistLtPow2Bool_spec X hC hA hE
        (M.app f (M.app (M.app ptNet (M.ofNat i)) (M.ofNat (M.evalNat1 h (m + 1))))) y m
      have hne_iff : dVal ≠ 0 ↔ dVal = 1 :=
        ⟨eq_one_of_le_one_of_ne_zero hsp.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
      exact hne_iff.trans hsp.2
    have hhit_ev : M.evalNat1 hitSeq m =
        M.toNat (M.app (M.app (opBddEx hC hA) missM)
          (M.ofNat (M.evalNat1 lenSeq (M.evalNat1 h (m + 1))))) := by
      conv_lhs => rw [M.evalNat1_def]
      simp only [hitSeq, compile_lam, eval_app, eval_val, eval_here, app_opAdd, app_base_b h,
        app_base_b lenSeq, M.toNat_ofNat]
      congr 3; refine M.ext_app fun u ↦ ?_
      simp only [missM, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1,
        app_opAdd, app_base_b h, M.toNat_ofNat]
    set exVal := M.toNat (M.app (M.app (opBddEx hC hA) missM)
      (M.ofNat (M.evalNat1 lenSeq (M.evalNat1 h (m + 1)))))
    have hex_iff : exVal ≠ 0 ↔ exVal = 1 :=
      ⟨eq_one_of_le_one_of_ne_zero (toNat_app_opBddEx_le hC hA _ _), fun h1 ↦ h1 ▸ one_ne_zero⟩
    rw [hhit_ev, hex_iff, toNat_app_opBddEx_eq_one_iff hC hA hQF]
    exact exists_congr fun i ↦ and_congr_right fun _ ↦ hmiss_ev i
  refine ⟨fun f h y ↦ (hR_raw f h y).1, fun f h hMap hMod y hy ↦ ⟨(hR_raw f h y).1, ?_⟩⟩
  rw [(hR_raw f h y).2]; constructor
  · intro hall
    let selIdx : M.carrier (.base ⇒ .base) :=
      (lam hC <| .app (.app (.val (opBddMin hC hA)) (lam hC <| .app (.val (opNot01 hC hA))
        (.app (.app (.app (.val (opDistLtPow2Bool X hC hA E))
          (.app (.val f) (.app (.app (.val ptNet) .here)
            (.app (.val h) (.app (.app (.val (opAdd hA)) v1) (.val (M.ofNat 1)))))))
          (.val y)) v1)))
        (.app (.val lenSeq)
          (.app (.val h) (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1)))))).compile
    let Q : M.carrier (.base ⇒ .base ⇒ .base) :=
      (lam hC <| .app (.app (.val ptNet) (.app (.val selIdx) .here))
        (.app (.val h) (.app (.app (.val (opAdd hA)) .here) (.val (M.ofNat 1))))).compile
    have hQ_app (m : M.natCarrier) : M.app Q (M.ofNat m) =
        M.app (M.app ptNet (M.ofNat (M.evalNat1 selIdx m))) (M.ofNat (M.evalNat1 h (m + 1))) := by
      simp only [Q, compile_lam, eval_app, eval_val, eval_here, app_base_b selIdx, app_opAdd,
        app_base_b h, M.toNat_ofNat]
    have hsel_spec (m : M.natCarrier) :
        M.evalNat1 selIdx m ≤ M.evalNat1 lenSeq (M.evalNat1 h (m + 1)) ∧
          X.DistLtPow2 (M.app f (M.app Q (M.ofNat m))) y m := by
      let missM : M.carrier (.base ⇒ .base) :=
        (lam hC <| .app (.val (opNot01 hC hA))
          (.app (.app (.app (.val (opDistLtPow2Bool X hC hA E))
            (.app (.val f) (.app (.app (.val ptNet) .here)
              (.val (M.ofNat (M.evalNat1 h (m + 1)))))))
            (.val y)) (.val (M.ofNat m)))).compile
      have hmiss_iff (i : M.natCarrier) : M.evalNat1 missM i = 0 ↔
          X.DistLtPow2 (M.app f (M.app (M.app ptNet (M.ofNat i))
            (M.ofNat (M.evalNat1 h (m + 1))))) y m := by
        conv_lhs => rw [M.evalNat1_def]
        simp only [missM, compile_lam, eval_app, eval_val, eval_here]
        set dVal := M.toNat (M.app (M.app (M.app (opDistLtPow2Bool X hC hA E)
          (M.app f (M.app (M.app ptNet (M.ofNat i)) (M.ofNat (M.evalNat1 h (m + 1)))))) y)
          (M.ofNat m))
        rw [show M.app (M.app (M.app (opDistLtPow2Bool X hC hA E) _) _) _ = M.ofNat dVal from
            (M.ofNat_toNat _).symm, ← M.evalNat1_def, evalNat1_opNot01_eq_zero_iff]
        have hsp := opDistLtPow2Bool_spec X hC hA hE
          (M.app f (M.app (M.app ptNet (M.ofNat i)) (M.ofNat (M.evalNat1 h (m + 1))))) y m
        have hne_iff : dVal ≠ 0 ↔ dVal = 1 :=
          ⟨eq_one_of_le_one_of_ne_zero hsp.1, fun h1 ↦ h1 ▸ one_ne_zero⟩
        exact hne_iff.trans hsp.2
      have hsel_eq : M.evalNat1 selIdx m =
          M.toNat (M.app (M.app (opBddMin hC hA) missM)
            (M.ofNat (M.evalNat1 lenSeq (M.evalNat1 h (m + 1))))) := by
        conv_lhs => rw [M.evalNat1_def]
        simp only [selIdx, compile_lam, eval_app, eval_val, eval_here, app_opAdd, app_base_b h,
          app_base_b lenSeq, M.toNat_ofNat]
        congr 3; refine M.ext_app fun u ↦ ?_
        simp only [missM, compile_lam, eval_lam, eval_app, eval_val, eval_here, eval_v1,
          app_opAdd, app_base_b h, M.toNat_ofNat]
      obtain ⟨hle, _, hiff, _⟩ := opBddMin_spec hC hA hQF missM
        (M.evalNat1 lenSeq (M.evalNat1 h (m + 1)))
      obtain ⟨i₀, hi₀_le, hi₀_d⟩ := hall m
      rw [hQ_app, hsel_eq]
      exact ⟨hle, (hmiss_iff _).mp (hiff.mpr ⟨i₀, hi₀_le, (hmiss_iff i₀).mpr hi₀_d⟩)⟩
    have hQ_pt (m : M.natCarrier) : X.IsPoint (M.app Q (M.ofNat m)) := by
      rw [hQ_app]; exact hWit'.1 _ _ (hsel_spec m).1
    obtain ⟨π, Q', x, hmono, hQ'_eq, hx, hT⟩ :=
      PaperLib.TypeStructure.CodedCSMS.exists_tendstoMetric_subseq_of_isCompact
        hRCA hEx hCmp hQ_pt
    refine ⟨x, hx, pointEq_of_seqCont_approx (hMod.isCont hMap).isSeqCont
      (fun k ↦ hQ'_eq k ▸ hQ_pt _) hx hy hT fun k ↦ ?_⟩
    rw [hQ'_eq]
    exact X.distLtPow2_mono (id_le_of_strictMono hRCA hmono k) (hsel_spec (M.evalNat1 π k)).2
  · rintro ⟨x, hx, hfx⟩ m
    have hMap' := (X.mapsPoints_iff X).mp hMap
    have hMod' := (X.isModulusUniformCont_iff X).mp hMod
    obtain ⟨i, hi_le, hid⟩ := hWit'.2 x hx (M.evalNat1 h (m + 1))
    exact ⟨i, hi_le, X.distLtPow2_triangle (hMap' _ (hWit'.1 _ _ hi_le)) (hMap' x hx) hy
      (hMod' (m + 1) _ x (hWit'.1 _ _ hi_le) hx hid) ((X.pointEq_iff).mp hfx (m + 1))⟩

/-- Strengthened form of Lemma 6.2 giving an everywhere $\{0,1\}$-valued range characteristic
functional `R`. -/
theorem exists_total_rangeCharFunctional_of_modelsExists2 {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) (hEx : M.ModelsExists2) {X : CodedCSMS M} (hCmp : X.IsCompact) :
    ∃ R : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
        (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base),
      (∀ f h y, M.toNat (M.app (M.app (M.app R f) h) y) ≤ 1) ∧ IsRangeCharFunctional X R := by
  obtain ⟨E, hE⟩ := hEx
  obtain ⟨lenSeq, ptNet, hWit⟩ := (X.isCompact_iff).mp hCmp
  exact ⟨_, rangeCharOp_spec hRCA hE hWit⟩

/-- **Lemma 6.2**: over $\mathsf{RCA}_0^\omega + (\exists^2)$, every compact
coded complete separable metric space $X$ admits a range characteristic functional $R$. -/
theorem exists_rangeCharFunctional_of_modelsExists2 {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    (hEx : M.ModelsExists2) {X : CodedCSMS M} (hCmp : X.IsCompact) :
    ∃ R : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
        (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base),
      IsRangeCharFunctional X R :=
  let ⟨R, _, hR⟩ := exists_total_rangeCharFunctional_of_modelsExists2 hRCA hEx hCmp; ⟨R, hR⟩

/-- Reversal of Lemma 6.3: a range characteristic functional on Cantor
space $2^{\mathbb{N}}$ yields Kleene's $(\exists^2)$ over $\mathsf{RCA}_0^\omega$. -/
theorem modelsExists2_of_cantor_rangeCharFunctional {M : TypeStructure} (hRCA : M.IsRCA0Omega)
    {R : M.carrier (((.base ⇒ .base) ⇒ (.base ⇒ .base)) ⇒
      (.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base)}
    (hR : IsRangeCharFunctional (cantorCSMS hRCA) R) : M.ModelsExists2 := by
  obtain ⟨hC, hA, hQF, _, _⟩ := M.isRCA0Omega_iff.mp hRCA
  let X := cantorCSMS hRCA
  let z₀ : M.carrier (.base ⇒ .base) := M.app (combK hC .base .base) (M.ofNat 0)
  let zeroPt : M.carrier (.base ⇒ .base) := cantorZeroPoint hC hA
  let T : M.carrier ((.base ⇒ .base) ⇒ (.base ⇒ .base) ⇒ (.base ⇒ .base)) :=
    (lam hC <| lam hC <| .app (.val (toCantorPoint hC hA))
      (.app (.val (opBddEx hC hA)) v1)).compile
  have hT_app (α x : M.carrier (.base ⇒ .base)) :
      M.app (M.app T α) x = M.app (toCantorPoint hC hA) (M.app (opBddEx hC hA) α) := by
    simp only [T, compile_lam2, eval_app, eval_val, eval_v1]
  have hT_map (α : M.carrier (.base ⇒ .base)) : X.MapsPoints X (M.app T α) :=
    (X.mapsPoints_iff X).mpr fun x _ ↦ by
      rw [hT_app]; exact isPoint_toCantorPoint hRCA _
  have hT_mod (α : M.carrier (.base ⇒ .base)) : X.IsModulusUniformCont X (M.app T α) z₀ :=
    (X.isModulusUniformCont_iff X).mpr fun k x y _ _ _ ↦ by
      rw [hT_app, hT_app]; exact X.distLtPow2_self (isPoint_toCantorPoint hRCA _) k
  let E : M.carrier ((.base ⇒ .base) ⇒ .base) :=
    (lam hC <| .app (.app (.app (.val R) (.app (.val T) .here)) (.val z₀)) (.val zeroPt)).compile
  have hE_ev (α : M.carrier (.base ⇒ .base)) :
      M.evalApp2 E α = M.toNat (M.app (M.app (M.app R (M.app T α)) z₀) zeroPt) := by
    simp only [E, M.evalApp2_def, compile_lam, eval_app, eval_val, eval_here]
  refine ⟨E, fun α ↦ ?_, fun α ↦ ?_⟩
  · rw [hE_ev]; exact (hR (M.app T α) z₀ (hT_map α) (hT_mod α) zeroPt
      (isPoint_cantorZeroPoint hRCA)).1
  · have hsp := hR (M.app T α) z₀ (hT_map α) (hT_mod α) zeroPt (isPoint_cantorZeroPoint hRCA)
    rw [hE_ev, show (M.toNat (M.app (M.app (M.app R (M.app T α)) z₀) zeroPt) = 0) ↔
        M.toNat (M.app (M.app (M.app R (M.app T α)) z₀) zeroPt) ≠ 1 from
      ⟨fun h0 ↦ h0 ▸ zero_ne_one, eq_zero_of_le_one_of_ne_one hsp.1⟩, ne_eq, hsp.2]
    have hbin_ex : M.IsBinSeq (M.app (opBddEx hC hA) α) := fun n ↦ by
      rw [M.evalNat1_def]; exact toNat_app_opBddEx_le hC hA α n
    have hbin_z₀ : M.IsBinSeq z₀ := fun n ↦ by
      simp only [z₀, M.evalNat1_def, app_combK, M.toNat_ofNat]; exact zero_le
    constructor
    · intro hnot; by_contra hno
      push Not at hno
      have heq_z₀ : M.app (opBddEx hC hA) α = z₀ := M.ext_evalNat1 fun n ↦ by
        simp only [z₀, M.evalNat1_def, app_combK, M.toNat_ofNat]
        exact (toNat_app_opBddEx_eq_zero_iff hC hA hQF α n).mpr fun t _ ↦ hno t
      refine hnot ⟨zeroPt, isPoint_cantorZeroPoint hRCA, ?_⟩
      dsimp only [zeroPt]
      rw [hT_app, heq_z₀, cantorZeroPoint_def, cantorConstPoint_def]
      exact X.pointEq_refl (isPoint_toCantorPoint hRCA z₀)
    · rintro ⟨m, hm0⟩ ⟨x, _, hpeq⟩
      dsimp only [zeroPt] at hpeq
      rw [hT_app, cantorZeroPoint_def, cantorConstPoint_def,
        cantorCSMS_pointEq_toCantorPoint_iff hRCA hbin_ex hbin_z₀] at hpeq
      have h1 : M.evalNat1 (M.app (opBddEx hC hA) α) m = 1 := by
        rw [M.evalNat1_def]; exact (toNat_app_opBddEx_eq_one_iff hC hA hQF α m).mpr ⟨m, le_rfl, hm0⟩
      have h0 : M.evalNat1 (M.app (opBddEx hC hA) α) m = 0 := by
        rw [hpeq]; simp only [z₀, M.evalNat1_def, app_combK, M.toNat_ofNat]
      exact one_ne_zero (h1.symm.trans h0)

/-- **Lemma 6.3**: over $\mathsf{RCA}_0^\omega$, the following are
equivalent:
1. Kleene's $(\exists^2)$;
2. every compact coded complete separable metric space $X$ admits a range characteristic functional;
3. Cantor space $2^{\mathbb{N}}$ admits a range characteristic functional. -/
theorem modelsExists2_tfae_rangeCharFunctional {M : TypeStructure} (hRCA : M.IsRCA0Omega) :
    List.TFAE [M.ModelsExists2,
      ∀ X : CodedCSMS M, X.IsCompact → ∃ R, IsRangeCharFunctional X R,
      ∃ R, IsRangeCharFunctional (cantorCSMS hRCA) R] := by
  tfae_have 1 → 2 := fun hEx X hCmp ↦ exists_rangeCharFunctional_of_modelsExists2 hRCA hEx hCmp
  tfae_have 2 → 3 := fun hall ↦ hall (cantorCSMS hRCA) (isCompact_cantorCSMS hRCA)
  tfae_have 3 → 1 := fun ⟨R, hR⟩ ↦ modelsExists2_of_cantor_rangeCharFunctional hRCA hR
  tfae_finish

end Papers.arxiv_2303_05355
