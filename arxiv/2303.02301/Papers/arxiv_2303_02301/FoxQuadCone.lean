module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Fox, Isaac Goldbring, Bradd Hart,
   "Locally universal C*-algebras with computable presentations", arXiv:2303.02301,
   https://arxiv.org/abs/2303.02301, DOI: https://doi.org/10.1016/j.jfa.2024.110652. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Papers.arxiv_2303_02301.ComputablePoly

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Archimedean Rational and Real Quadratic Modules for c.e. Presentations

This module constructs the syntactic rational quadratic-module certificate cone `CRat E` and real
quadratic-module cone `CReal E` associated to a computably enumerable presentation
`E : CEPresentation`, proves that every valid certificate evaluates to a positive element in
`E.Algebra`, and proves the quantitative `ℚ(i)`-rounding theorem (`round_CReal_to_CRat`) used in
Fox's upper-c.e. operator-norm theorem (`arXiv:2303.02301`, `main.tex:259, 317, 483`) under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology PaperLib PaperLib.CStarAlgebra
open scoped ComplexOrder

/-- Syntactic rational quadratic-module certificate for `E : CEPresentation`. -/
abbrev QuadCert : Type :=
  List (RatCode × RatStarPoly ℕ) ×
    List (ℕ × RatCode × RatStarPoly ℕ) ×
    List (ℕ × RatCode × RatStarPoly ℕ)

/-- Rational `⋆`-polynomial `(genBound n)² · 1 - X_n* X_n`. -/
def genRelPoly (E : CEPresentation) (n : ℕ) : RatStarPoly ℕ :=
  RatStarPoly.sub (RatStarPoly.const ⟨(E.genBound n).toRat ^ 2, 0⟩)
    (RatStarPoly.mul (RatStarPoly.starVar n) (RatStarPoly.var n))

/-- Rational `⋆`-polynomial `a² · 1 - p* p` for `rr : RatCStarRelation ℕ`. -/
def enumRelPoly (rr : RatCStarRelation ℕ) : RatStarPoly ℕ :=
  RatStarPoly.sub (RatStarPoly.const ⟨rr.bound.toRat ^ 2, 0⟩)
    (RatStarPoly.mul (RatStarPoly.starPoly rr.poly) rr.poly)

/-- Evaluate a syntactic `QuadCert` into a `RatStarPoly ℕ`. -/
def evalQuadCert (E : CEPresentation) (cert : QuadCert) : RatStarPoly ℕ :=
  let s₁ := cert.1.foldr (fun ws acc ↦
    RatStarPoly.add
      (RatStarPoly.smul ⟨ws.1.val, 0⟩
        (RatStarPoly.mul (RatStarPoly.starPoly ws.2) ws.2)) acc) []
  let s₂ := cert.2.1.foldr (fun nwc acc ↦
    RatStarPoly.add
      (RatStarPoly.smul ⟨nwc.2.1.val, 0⟩
        (RatStarPoly.mul
          (RatStarPoly.mul (RatStarPoly.starPoly nwc.2.2) (genRelPoly E nwc.1))
          nwc.2.2)) acc) []
  let s₃ := cert.2.2.foldr (fun mwc acc ↦
    match E.relEnum mwc.1 with
    | none => acc
    | some rr =>
      RatStarPoly.add
        (RatStarPoly.smul ⟨mwc.2.1.val, 0⟩
          (RatStarPoly.mul
            (RatStarPoly.mul (RatStarPoly.starPoly mwc.2.2) (enumRelPoly rr))
            mwc.2.2)) acc) []
  RatStarPoly.add s₁ (RatStarPoly.add s₂ s₃)

/-- Nonnegativity of all rational weights in a `QuadCert`. -/
@[expose] def validQuadCert (cert : QuadCert) : Prop :=
  (∀ ws ∈ cert.1, 0 ≤ ws.1.val) ∧
    (∀ nwc ∈ cert.2.1, 0 ≤ nwc.2.1.val) ∧
    (∀ mwc ∈ cert.2.2, 0 ≤ mwc.2.1.val)

/-- A concrete nontrivial quadratic-cone certificate with unit weight on the constant polynomial `1`
is valid. -/
theorem validQuadCert_unit : validQuadCert ([(⟨1⟩, RatStarPoly.one ℕ)], [], []) := by
  refine ⟨fun ws hws ↦ ?_, by simp, by simp⟩
  simp only [List.mem_singleton] at hws
  rw [hws]
  norm_num

/-- Uniform partial-recursive computability of `evalQuadCert (E a)` for any computable family
`E : α → CEPresentation`. -/
theorem computable_evalQuadCert_family {α : Type*} [Primcodable α] (E : α → CEPresentation)
    (hgb : _root_.Computable₂ fun (a : α) (n : ℕ) ↦ (E a).genBound n)
    (hrel : _root_.Computable₂ fun (a : α) (m : ℕ) ↦ (E a).relEnum m) :
    _root_.Computable₂ (fun (a : α) (cert : QuadCert) ↦ evalQuadCert (E a) cert) := by
  have hrat_const : _root_.Computable (fun r : RatCode ↦ RatStarPoly.const (ι := ℕ) ⟨r.val, 0⟩) :=
    RatStarPoly.primrec_const.to_comp.comp
      (GaussianRat.computable_mkCode.comp _root_.Computable.id
        (_root_.Computable.const (⟨0⟩ : RatCode)))
  have hgenRel : _root_.Computable₂ (fun (a : α) (n : ℕ) ↦ genRelPoly (E a) n) := by
    have hb : _root_.Computable (fun p : α × ℕ ↦ (⟨((E p.1).genBound p.2).toRat⟩ : RatCode)) :=
      RatCode.computable_ofDyadic.comp
        (hgb.comp _root_.Computable.fst _root_.Computable.snd)
    have hb2 : _root_.Computable
        (fun p : α × ℕ ↦ (⟨((E p.1).genBound p.2).toRat ^ 2⟩ : RatCode)) :=
      (RatCode.computable_mul.comp hb hb).of_eq fun _ ↦ by ext; ring
    exact _root_.Computable.to₂ <|
      RatStarPoly.computable_sub.comp (hrat_const.comp hb2)
        (RatStarPoly.primrec_mul_starVar_var.to_comp.comp _root_.Computable.snd)
  have henumRel : _root_.Computable enumRelPoly := by
    have hpair : Primrec (RatCStarRelation.equivProd ℕ) :=
      Primrec.encode_iff.mp Primrec.encode
    have hpoly : Primrec (RatCStarRelation.poly (ι := ℕ)) :=
      (Primrec.fst.comp hpair).of_eq fun _ ↦ by simp
    have hbd : _root_.Computable (fun rr : RatCStarRelation ℕ ↦ (⟨rr.bound.toRat⟩ : RatCode)) :=
      RatCode.computable_ofDyadic.comp ((Primrec.snd.comp hpair).of_eq fun _ ↦ by simp).to_comp
    have hbd2 : _root_.Computable
        (fun rr : RatCStarRelation ℕ ↦ (⟨rr.bound.toRat ^ 2⟩ : RatCode)) :=
      (RatCode.computable_mul.comp hbd hbd).of_eq fun _ ↦ by ext; ring
    exact RatStarPoly.computable_sub.comp (hrat_const.comp hbd2)
      (RatStarPoly.computable_mul.comp (RatStarPoly.computable_starPoly.comp hpoly.to_comp)
        hpoly.to_comp)
  let P := α × QuadCert
  let r0 : _root_.Computable (fun _ : P × ((RatCode × RatStarPoly ℕ) × RatStarPoly ℕ) ↦
      (⟨0⟩ : RatCode)) := _root_.Computable.const (⟨0⟩ : RatCode)
  have hs₁ : _root_.Computable (fun ac : P ↦ ac.2.1.foldr (fun ws acc ↦
      RatStarPoly.add (RatStarPoly.smul ⟨ws.1.val, 0⟩
        (RatStarPoly.mul (RatStarPoly.starPoly ws.2) ws.2)) acc) ([] : RatStarPoly ℕ)) := by
    have hw := GaussianRat.computable_mkCode.comp
      (_root_.Computable.fst.comp (_root_.Computable.fst.comp _root_.Computable.snd)) r0
    have hs : _root_.Computable
        (fun x : P × ((RatCode × RatStarPoly ℕ) × RatStarPoly ℕ) ↦ x.2.1.2) :=
      _root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd)
    have hstep₁ : _root_.Computable
        (fun x : P × ((RatCode × RatStarPoly ℕ) × RatStarPoly ℕ) ↦
          RatStarPoly.add (RatStarPoly.smul ⟨x.2.1.1.val, 0⟩
            (RatStarPoly.mul (RatStarPoly.starPoly x.2.1.2) x.2.1.2)) x.2.2) :=
      RatStarPoly.computable_add.comp (RatStarPoly.computable_smul.comp hw
        (RatStarPoly.computable_mul.comp (RatStarPoly.computable_starPoly.comp hs) hs))
        (_root_.Computable.snd.comp _root_.Computable.snd)
    exact computable_list_foldr (_root_.Computable.fst.comp _root_.Computable.snd)
      (_root_.Computable.const ([] : RatStarPoly ℕ)) (_root_.Computable.to₂ hstep₁)
  let Q23 := P × ((ℕ × RatCode × RatStarPoly ℕ) × RatStarPoly ℕ)
  have ha23 : _root_.Computable (fun x : Q23 ↦ x.1.1) :=
    _root_.Computable.fst.comp _root_.Computable.fst
  have hn23 : _root_.Computable (fun x : Q23 ↦ x.2.1.1) :=
    _root_.Computable.fst.comp (_root_.Computable.fst.comp _root_.Computable.snd)
  have hw23 : _root_.Computable (fun x : Q23 ↦ (⟨x.2.1.2.1.val, 0⟩ : GaussianRat)) :=
    GaussianRat.computable_mkCode.comp (_root_.Computable.fst.comp
      (_root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd)))
      (_root_.Computable.const (⟨0⟩ : RatCode))
  have hc23 : _root_.Computable (fun x : Q23 ↦ x.2.1.2.2) :=
    _root_.Computable.snd.comp
      (_root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd))
  have hacc23 : _root_.Computable (fun x : Q23 ↦ x.2.2) :=
    _root_.Computable.snd.comp _root_.Computable.snd
  have hs₂ : _root_.Computable (fun ac : P ↦ ac.2.2.1.foldr (fun nwc acc ↦
      RatStarPoly.add (RatStarPoly.smul ⟨nwc.2.1.val, 0⟩
        (RatStarPoly.mul (RatStarPoly.mul (RatStarPoly.starPoly nwc.2.2)
          (genRelPoly (E ac.1) nwc.1)) nwc.2.2)) acc) ([] : RatStarPoly ℕ)) := by
    have hstep₂ : _root_.Computable (fun x : Q23 ↦
        RatStarPoly.add (RatStarPoly.smul ⟨x.2.1.2.1.val, 0⟩
          (RatStarPoly.mul (RatStarPoly.mul (RatStarPoly.starPoly x.2.1.2.2)
            (genRelPoly (E x.1.1) x.2.1.1)) x.2.1.2.2)) x.2.2) :=
      RatStarPoly.computable_add.comp (RatStarPoly.computable_smul.comp hw23
        (RatStarPoly.computable_mul.comp (RatStarPoly.computable_mul.comp
          (RatStarPoly.computable_starPoly.comp hc23) (hgenRel.comp ha23 hn23)) hc23)) hacc23
    exact computable_list_foldr
      (_root_.Computable.fst.comp (_root_.Computable.snd.comp _root_.Computable.snd))
      (_root_.Computable.const ([] : RatStarPoly ℕ)) (_root_.Computable.to₂ hstep₂)
  have hs₃ : _root_.Computable (fun ac : P ↦ ac.2.2.2.foldr (fun mwc acc ↦
      match (E ac.1).relEnum mwc.1 with
      | none => acc
      | some rr => RatStarPoly.add (RatStarPoly.smul ⟨mwc.2.1.val, 0⟩
          (RatStarPoly.mul (RatStarPoly.mul (RatStarPoly.starPoly mwc.2.2) (enumRelPoly rr))
            mwc.2.2)) acc) ([] : RatStarPoly ℕ)) := by
    have hsome : _root_.Computable₂ fun (x : Q23) (rr : RatCStarRelation ℕ) ↦
        RatStarPoly.add (RatStarPoly.smul ⟨x.2.1.2.1.val, 0⟩
          (RatStarPoly.mul (RatStarPoly.mul (RatStarPoly.starPoly x.2.1.2.2) (enumRelPoly rr))
            x.2.1.2.2)) x.2.2 :=
      _root_.Computable.to₂ <| RatStarPoly.computable_add.comp
        (RatStarPoly.computable_smul.comp (hw23.comp _root_.Computable.fst)
          (RatStarPoly.computable_mul.comp (RatStarPoly.computable_mul.comp
            (RatStarPoly.computable_starPoly.comp (hc23.comp _root_.Computable.fst))
            (henumRel.comp _root_.Computable.snd)) (hc23.comp _root_.Computable.fst)))
        (hacc23.comp _root_.Computable.fst)
    have hstep₃ : _root_.Computable (fun x : Q23 ↦
        match (E x.1.1).relEnum x.2.1.1 with
        | none => x.2.2
        | some rr => RatStarPoly.add (RatStarPoly.smul ⟨x.2.1.2.1.val, 0⟩
            (RatStarPoly.mul (RatStarPoly.mul (RatStarPoly.starPoly x.2.1.2.2) (enumRelPoly rr))
              x.2.1.2.2)) x.2.2) :=
      (_root_.Computable.option_casesOn (hrel.comp ha23 hn23) hacc23 hsome).of_eq
        fun ⟨ac, ⟨mwc, _⟩⟩ ↦ by cases (E ac.1).relEnum mwc.1 <;> rfl
    exact computable_list_foldr
      (_root_.Computable.snd.comp (_root_.Computable.snd.comp _root_.Computable.snd))
      (_root_.Computable.const ([] : RatStarPoly ℕ)) (_root_.Computable.to₂ hstep₃)
  exact _root_.Computable.to₂ <|
    RatStarPoly.computable_add.comp hs₁ (RatStarPoly.computable_add.comp hs₂ hs₃)

theorem computable_evalQuadCert (E : CEPresentation) :
    _root_.Computable (evalQuadCert E) :=
  (computable_evalQuadCert_family (fun _ : Unit ↦ E)
    (_root_.Computable.to₂ (E.computable_genBound.comp _root_.Computable.snd))
    (_root_.Computable.to₂ (E.computable_relEnum.comp _root_.Computable.snd))).comp
    (_root_.Computable.const ()) _root_.Computable.id

private theorem computablePred_forall_mem_list {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : ComputablePred p) : ComputablePred (fun L : List α ↦ ∀ x ∈ L, p x) := by
  classical
  let f (L : List α) : Bool := L.foldr (fun x acc ↦ decide (p x) && acc) true
  have hf : _root_.Computable f :=
    computable_list_foldr _root_.Computable.id (_root_.Computable.const true)
      (_root_.Computable.to₂ <|
        Primrec.and.to_comp.comp
          (hp.decide.comp (_root_.Computable.fst.comp _root_.Computable.snd))
          (_root_.Computable.snd.comp _root_.Computable.snd))
  refine (_root_.Computable.computablePred (p := fun L : List α ↦ f L = true)
    (hf.of_eq fun L ↦ by simp)).of_eq fun L ↦ ?_
  dsimp [f]
  induction L with
  | nil => simp
  | cons hd tl ih => simp [Bool.and_eq_true, decide_eq_true_eq, ih]

theorem computablePred_validQuadCert : ComputablePred validQuadCert := by
  have hnn : ComputablePred (fun r : RatCode ↦ 0 ≤ r.val) :=
    RatCode.computablePred_le.comp
      (_root_.Computable.pair (_root_.Computable.const (⟨0⟩ : RatCode)) _root_.Computable.id)
  have h1 : ComputablePred (fun L : List (RatCode × RatStarPoly ℕ) ↦ ∀ ws ∈ L, 0 ≤ ws.1.val) :=
    computablePred_forall_mem_list (hnn.comp _root_.Computable.fst)
  have h23 : ComputablePred
      (fun L : List (ℕ × RatCode × RatStarPoly ℕ) ↦ ∀ x ∈ L, 0 ≤ x.2.1.val) :=
    computablePred_forall_mem_list
      (hnn.comp (_root_.Computable.fst.comp _root_.Computable.snd))
  exact ((h1.comp _root_.Computable.fst).and
    ((h23.comp (_root_.Computable.fst.comp _root_.Computable.snd)).and
      (h23.comp (_root_.Computable.snd.comp _root_.Computable.snd)))).of_eq fun _ ↦ Iff.rfl

theorem evalQuadCert_nonneg (E : CEPresentation) {cert : QuadCert}
    (hvalid : validQuadCert cert) :
    let _ := CStarAlgebra.spectralOrder E.Algebra
    0 ≤ (evalQuadCert E cert).eval E.gen := by
  let _ := CStarAlgebra.spectralOrder E.Algebra
  have _ := CStarAlgebra.spectralOrderedRing E.Algebra
  have hrat_smul : ∀ {w : ℚ} {x : E.Algebra}, 0 ≤ w → 0 ≤ x →
      0 ≤ (GaussianRat.toComplex ⟨w, 0⟩) • x := by
    intro w x hw hx
    have hcoe : GaussianRat.toComplex ⟨w, 0⟩ = ((w : ℝ) : ℂ) := by simp
    rw [hcoe, Complex.coe_smul]
    exact smul_nonneg (by exact_mod_cast hw) hx
  have hconj_nonneg : ∀ {x : E.Algebra} (c : E.Algebra), 0 ≤ x → 0 ≤ star c * x * c := by
    intro x c hx
    obtain ⟨r, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    have heq : star c * (star r * r) * c = star (r * c) * (r * c) := by simp [mul_assoc]
    rw [heq]
    exact star_mul_self_nonneg _
  have hrep := UniversalCStarAlgebra.isRepresentation_ι E.relations E.hasGeneratorBounds
  have hgen_nonneg : ∀ n : ℕ, 0 ≤ (genRelPoly E n).eval E.gen := fun n ↦ by
    have hnorm : ‖E.gen n‖ ≤ (E.genBound n).toReal := E.norm_gen_le n
    have hsq : ‖star (E.gen n) * E.gen n‖ ≤ (E.genBound n).toReal ^ 2 := by
      rw [CStarRing.norm_star_mul_self, ← sq]
      nlinarith [norm_nonneg (E.gen n)]
    have hle := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _)
      (star_mul_self_nonneg _)).mp hsq
    have halg : (genRelPoly E n).eval E.gen =
        algebraMap ℝ E.Algebra ((E.genBound n).toReal ^ 2) - star (E.gen n) * E.gen n := by
      simp only [genRelPoly, RatStarPoly.eval_sub, RatStarPoly.eval_const,
        RatStarPoly.eval_mul, RatStarPoly.eval_starVar, RatStarPoly.eval_var]
      congr 1
      rw [IsScalarTower.algebraMap_apply ℝ ℂ E.Algebra, Algebra.algebraMap_eq_smul_one]
      congr 1
      simp [← DyadicRat.coe_toRat]
    rw [halg]
    exact sub_nonneg.mpr hle
  have henum_nonneg : ∀ {m : ℕ} {rr : RatCStarRelation ℕ},
      E.relEnum m = some rr → 0 ≤ (enumRelPoly rr).eval E.gen := by
    intro m rr hrr
    have hnorm : ‖rr.poly.eval E.gen‖ ≤ rr.bound.toReal :=
      hrep rr.toCStarRelation (Or.inr ⟨m, rr, hrr, rfl⟩)
    have hsq : ‖star (rr.poly.eval E.gen) * rr.poly.eval E.gen‖ ≤ rr.bound.toReal ^ 2 := by
      rw [CStarRing.norm_star_mul_self, ← sq]
      nlinarith [norm_nonneg (rr.poly.eval E.gen)]
    have hle := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _)
      (star_mul_self_nonneg _)).mp hsq
    have halg : (enumRelPoly rr).eval E.gen =
        algebraMap ℝ E.Algebra (rr.bound.toReal ^ 2) -
          star (rr.poly.eval E.gen) * rr.poly.eval E.gen := by
      simp only [enumRelPoly, RatStarPoly.eval_sub, RatStarPoly.eval_const,
        RatStarPoly.eval_mul, RatStarPoly.eval_starPoly]
      congr 1
      rw [IsScalarTower.algebraMap_apply ℝ ℂ E.Algebra, Algebra.algebraMap_eq_smul_one]
      congr 1
      simp [← DyadicRat.coe_toRat]
    rw [halg]
    exact sub_nonneg.mpr hle
  rcases cert with ⟨L₁, L₂, L₃⟩
  rcases hvalid with ⟨h1, h2, h3⟩
  dsimp [evalQuadCert]
  simp only [RatStarPoly.eval_add]
  refine add_nonneg ?_ (add_nonneg ?_ ?_)
  · clear h2 h3
    induction L₁ with
    | nil => simp
    | cons ws tl ih =>
      simp only [List.foldr_cons, RatStarPoly.eval_add, RatStarPoly.eval_smul,
        RatStarPoly.eval_mul, RatStarPoly.eval_starPoly]
      exact add_nonneg (hrat_smul (h1 ws List.mem_cons_self) (star_mul_self_nonneg _))
        (ih fun x hx ↦ h1 x (List.mem_cons_of_mem ws hx))
  · clear h1 h3
    induction L₂ with
    | nil => simp
    | cons nwc tl ih =>
      simp only [List.foldr_cons, RatStarPoly.eval_add, RatStarPoly.eval_smul,
        RatStarPoly.eval_mul, RatStarPoly.eval_starPoly]
      exact add_nonneg (hrat_smul (h2 nwc List.mem_cons_self)
        (hconj_nonneg _ (hgen_nonneg nwc.1)))
        (ih fun x hx ↦ h2 x (List.mem_cons_of_mem nwc hx))
  · clear h1 h2
    induction L₃ with
    | nil => simp
    | cons mwc tl ih =>
      dsimp only [List.foldr_cons]
      have ihtl := ih fun x hx ↦ h3 x (List.mem_cons_of_mem mwc hx)
      cases hrr : E.relEnum mwc.1 with
      | none => dsimp only; exact ihtl
      | some rr =>
        dsimp only
        simp only [RatStarPoly.eval_add, RatStarPoly.eval_smul,
          RatStarPoly.eval_mul, RatStarPoly.eval_starPoly]
        exact add_nonneg (hrat_smul (h3 mwc List.mem_cons_self)
          (hconj_nonneg _ (henum_nonneg hrr))) ihtl

/-- Rational quadratic-module cone `CRat E ⊆ TauCeti.StarPolynomial ℂ ℕ`. -/
@[expose] def CRat (E : CEPresentation) : Set (TauCeti.StarPolynomial ℂ ℕ) :=
  {P | ∃ cert : QuadCert, validQuadCert cert ∧ (evalQuadCert E cert).toStarPolynomial = P}

theorem toStarPolynomial_genRelPoly (E : CEPresentation) (n : ℕ) :
    (genRelPoly E n).toStarPolynomial =
      (((E.genBound n).toReal ^ 2 : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
        star (TauCeti.StarPolynomial.X n) * TauCeti.StarPolynomial.X n := by
  simp only [genRelPoly, RatStarPoly.toStarPolynomial_sub, RatStarPoly.toStarPolynomial_const,
    RatStarPoly.toStarPolynomial_mul, RatStarPoly.toStarPolynomial_starVar,
    RatStarPoly.toStarPolynomial_var]
  congr 2
  simp [← DyadicRat.coe_toRat]

theorem toStarPolynomial_enumRelPoly (rr : RatCStarRelation ℕ) :
    (enumRelPoly rr).toStarPolynomial =
      ((rr.bound.toReal ^ 2 : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
        star rr.poly.toStarPolynomial * rr.poly.toStarPolynomial := by
  simp only [enumRelPoly, RatStarPoly.toStarPolynomial_sub, RatStarPoly.toStarPolynomial_const,
    RatStarPoly.toStarPolynomial_mul, RatStarPoly.toStarPolynomial_starPoly]
  congr 2
  simp [← DyadicRat.coe_toRat]

theorem zero_mem_CRat (E : CEPresentation) : 0 ∈ CRat E :=
  ⟨([], [], []), ⟨by simp, by simp, by simp⟩, by simp [evalQuadCert]⟩

theorem add_mem_CRat {E : CEPresentation} {P₁ P₂ : TauCeti.StarPolynomial ℂ ℕ}
    (h1 : P₁ ∈ CRat E) (h2 : P₂ ∈ CRat E) : P₁ + P₂ ∈ CRat E := by
  obtain ⟨⟨a₁, b₁, c₁⟩, ⟨ha₁, hb₁, hc₁⟩, rfl⟩ := h1
  obtain ⟨⟨a₂, b₂, c₂⟩, ⟨ha₂, hb₂, hc₂⟩, rfl⟩ := h2
  refine ⟨(a₁ ++ a₂, b₁ ++ b₂, c₁ ++ c₂), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx; exact (List.mem_append.mp hx).elim (ha₁ x) (ha₂ x)
  · intro x hx; exact (List.mem_append.mp hx).elim (hb₁ x) (hb₂ x)
  · intro x hx; exact (List.mem_append.mp hx).elim (hc₁ x) (hc₂ x)
  · clear ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
    have hfold_init : ∀ {α : Type} (f : α → RatStarPoly ℕ) (L : List α) (init : RatStarPoly ℕ),
        RatStarPoly.toStarPolynomial
          (L.foldr (fun x acc ↦ RatStarPoly.add (f x) acc) init) =
          RatStarPoly.toStarPolynomial
            (L.foldr (fun x acc ↦ RatStarPoly.add (f x) acc) ([] : RatStarPoly ℕ)) +
          init.toStarPolynomial := fun f L init ↦ by
      induction L with
      | nil => simp
      | cons hd tl ih => simp only [List.foldr_cons, RatStarPoly.toStarPolynomial_add, ih,
        add_assoc]
    let stepOpt (mwc : ℕ × RatCode × RatStarPoly ℕ) (acc : RatStarPoly ℕ) : RatStarPoly ℕ :=
      match E.relEnum mwc.1 with
      | none => acc
      | some rr => RatStarPoly.add (RatStarPoly.smul ⟨mwc.2.1.val, 0⟩
          (RatStarPoly.mul (RatStarPoly.mul (RatStarPoly.starPoly mwc.2.2) (enumRelPoly rr))
            mwc.2.2)) acc
    have hfold_opt_init : ∀ (L : List (ℕ × RatCode × RatStarPoly ℕ)) (init : RatStarPoly ℕ),
        RatStarPoly.toStarPolynomial (L.foldr stepOpt init) =
          RatStarPoly.toStarPolynomial (L.foldr stepOpt ([] : RatStarPoly ℕ)) +
            init.toStarPolynomial := fun L init ↦ by
      induction L with
      | nil => simp
      | cons hd tl ih =>
        rw [List.foldr_cons, List.foldr_cons]
        change RatStarPoly.toStarPolynomial
            (match E.relEnum hd.1 with
             | none => tl.foldr stepOpt init
             | some rr => RatStarPoly.add (RatStarPoly.smul ⟨hd.2.1.val, 0⟩
                 (RatStarPoly.mul (RatStarPoly.mul (RatStarPoly.starPoly hd.2.2) (enumRelPoly rr))
                   hd.2.2)) (tl.foldr stepOpt init)) =
          RatStarPoly.toStarPolynomial
            (match E.relEnum hd.1 with
             | none => tl.foldr stepOpt ([] : RatStarPoly ℕ)
             | some rr => RatStarPoly.add (RatStarPoly.smul ⟨hd.2.1.val, 0⟩
                 (RatStarPoly.mul (RatStarPoly.mul (RatStarPoly.starPoly hd.2.2) (enumRelPoly rr))
                   hd.2.2)) (tl.foldr stepOpt ([] : RatStarPoly ℕ))) + init.toStarPolynomial
        cases E.relEnum hd.1 with
        | none => dsimp only; exact ih
        | some rr => dsimp only; simp only [RatStarPoly.toStarPolynomial_add, ih, add_assoc]
    dsimp [evalQuadCert]
    simp only [RatStarPoly.toStarPolynomial_add]
    let f₁ (ws : RatCode × RatStarPoly ℕ) : RatStarPoly ℕ :=
      RatStarPoly.smul ⟨ws.1.val, 0⟩ (RatStarPoly.mul (RatStarPoly.starPoly ws.2) ws.2)
    let f₂ (nwc : ℕ × RatCode × RatStarPoly ℕ) : RatStarPoly ℕ :=
      RatStarPoly.smul ⟨nwc.2.1.val, 0⟩
        (RatStarPoly.mul (RatStarPoly.mul (RatStarPoly.starPoly nwc.2.2) (genRelPoly E nwc.1))
          nwc.2.2)
    rw [List.foldr_append, List.foldr_append, List.foldr_append, hfold_init f₁ a₁,
      hfold_init f₂ b₁, hfold_opt_init c₁]
    abel

theorem rat_smul_mem_CRat {E : CEPresentation} {w : ℚ} (hw : 0 ≤ w)
    {P : TauCeti.StarPolynomial ℂ ℕ} (hP : P ∈ CRat E) :
    ((w : ℝ) : ℂ) • P ∈ CRat E := by
  obtain ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩ := hP
  refine ⟨(a.map fun ws ↦ (⟨w * ws.1.val⟩, ws.2),
           b.map fun nwc ↦ (nwc.1, ⟨w * nwc.2.1.val⟩, nwc.2.2),
           c.map fun mwc ↦ (mwc.1, ⟨w * mwc.2.1.val⟩, mwc.2.2)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx; rcases List.mem_map.mp hx with ⟨ws, hws, rfl⟩; exact mul_nonneg hw (ha ws hws)
  · intro x hx; rcases List.mem_map.mp hx with ⟨nwc, hnwc, rfl⟩; exact mul_nonneg hw (hb nwc hnwc)
  · intro x hx; rcases List.mem_map.mp hx with ⟨mwc, hmwc, rfl⟩; exact mul_nonneg hw (hc mwc hmwc)
  · clear ha hb hc
    have hcoe : ∀ q : ℚ, GaussianRat.toComplex ⟨w * q, 0⟩ =
        ((w : ℝ) : ℂ) * GaussianRat.toComplex ⟨q, 0⟩ := fun q ↦ by
      simp only [GaussianRat.toComplex_mk]; push_cast; ring
    dsimp only [evalQuadCert]
    simp only [RatStarPoly.toStarPolynomial_add, smul_add]
    congr 1
    · induction a with
      | nil => simp only [List.map_nil, List.foldr_nil, RatStarPoly.toStarPolynomial_nil, smul_zero]
      | cons hd tl ih =>
        simp only [List.map_cons, List.foldr_cons, RatStarPoly.toStarPolynomial_add,
          RatStarPoly.toStarPolynomial_smul, hcoe, mul_smul, smul_add, ih]
    · congr 1
      · induction b with
        | nil =>
          simp only [List.map_nil, List.foldr_nil, RatStarPoly.toStarPolynomial_nil, smul_zero]
        | cons hd tl ih =>
          simp only [List.map_cons, List.foldr_cons, RatStarPoly.toStarPolynomial_add,
            RatStarPoly.toStarPolynomial_smul, hcoe, mul_smul, smul_add, ih]
      · induction c with
        | nil =>
          simp only [List.map_nil, List.foldr_nil, RatStarPoly.toStarPolynomial_nil, smul_zero]
        | cons hd tl ih =>
          rw [List.map_cons, List.foldr_cons, List.foldr_cons]
          dsimp only
          cases E.relEnum hd.1 with
          | none => dsimp only; exact ih
          | some rr =>
            dsimp only
            simp only [RatStarPoly.toStarPolynomial_add, RatStarPoly.toStarPolynomial_smul,
              hcoe, mul_smul, smul_add, ih]

theorem conj_mem_CRat {E : CEPresentation} (u : RatStarPoly ℕ)
    {P : TauCeti.StarPolynomial ℂ ℕ} (hP : P ∈ CRat E) :
    star u.toStarPolynomial * P * u.toStarPolynomial ∈ CRat E := by
  obtain ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩ := hP
  refine ⟨(a.map fun ws ↦ (ws.1, RatStarPoly.mul ws.2 u),
           b.map fun nwc ↦ (nwc.1, nwc.2.1, RatStarPoly.mul nwc.2.2 u),
           c.map fun mwc ↦ (mwc.1, mwc.2.1, RatStarPoly.mul mwc.2.2 u)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx; rcases List.mem_map.mp hx with ⟨ws, hws, rfl⟩; exact ha ws hws
  · intro x hx; rcases List.mem_map.mp hx with ⟨nwc, hnwc, rfl⟩; exact hb nwc hnwc
  · intro x hx; rcases List.mem_map.mp hx with ⟨mwc, hmwc, rfl⟩; exact hc mwc hmwc
  · clear ha hb hc
    dsimp [evalQuadCert]
    simp only [RatStarPoly.toStarPolynomial_add, add_mul, mul_add]
    congr 1
    · induction a with
      | nil =>
        simp only [List.map_nil, List.foldr_nil, RatStarPoly.toStarPolynomial_nil,
          mul_zero, zero_mul]
      | cons hd tl ih =>
        simp only [List.map_cons, List.foldr_cons, RatStarPoly.toStarPolynomial_add,
          RatStarPoly.toStarPolynomial_smul, RatStarPoly.toStarPolynomial_mul,
          RatStarPoly.toStarPolynomial_starPoly, star_mul, ih, add_mul, mul_add,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
    · congr 1
      · induction b with
        | nil =>
          simp only [List.map_nil, List.foldr_nil, RatStarPoly.toStarPolynomial_nil,
            mul_zero, zero_mul]
        | cons hd tl ih =>
          simp only [List.map_cons, List.foldr_cons, RatStarPoly.toStarPolynomial_add,
            RatStarPoly.toStarPolynomial_smul, RatStarPoly.toStarPolynomial_mul,
            RatStarPoly.toStarPolynomial_starPoly, star_mul, ih, add_mul, mul_add,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
      · induction c with
        | nil =>
          simp only [List.map_nil, List.foldr_nil, RatStarPoly.toStarPolynomial_nil,
            mul_zero, zero_mul]
        | cons hd tl ih =>
          rw [List.map_cons, List.foldr_cons, List.foldr_cons]
          dsimp only
          cases E.relEnum hd.1 with
          | none => dsimp only; exact ih
          | some rr =>
            dsimp only
            simp only [RatStarPoly.toStarPolynomial_add, RatStarPoly.toStarPolynomial_smul,
              RatStarPoly.toStarPolynomial_mul, RatStarPoly.toStarPolynomial_starPoly,
              star_mul, ih, add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
              mul_assoc]

theorem sos_mem_CRat (E : CEPresentation) (s : RatStarPoly ℕ) :
    star s.toStarPolynomial * s.toStarPolynomial ∈ CRat E := by
  refine ⟨([((⟨1⟩ : RatCode), s)], [], []), ⟨by simp, by simp, by simp⟩, ?_⟩
  dsimp [evalQuadCert]
  have h1 : GaussianRat.toComplex ⟨1, 0⟩ = 1 := by simp
  simp [h1]

theorem rat_const_mem_CRat (E : CEPresentation) {w : ℚ} (hw : 0 ≤ w) :
    ((w : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) ∈ CRat E := by
  simpa using rat_smul_mem_CRat hw (sos_mem_CRat E (RatStarPoly.one ℕ))

theorem genRel_mem_CRat (E : CEPresentation) (n : ℕ) :
    (genRelPoly E n).toStarPolynomial ∈ CRat E := by
  refine ⟨([], [(n, (⟨1⟩ : RatCode), RatStarPoly.one ℕ)], []),
    ⟨by simp, by simp, by simp⟩, ?_⟩
  dsimp [evalQuadCert]
  have h1 : GaussianRat.toComplex ⟨1, 0⟩ = 1 := by simp
  simp [h1]

theorem enumRel_mem_CRat (E : CEPresentation) {m : ℕ} {rr : RatCStarRelation ℕ}
    (hrr : E.relEnum m = some rr) :
    (enumRelPoly rr).toStarPolynomial ∈ CRat E := by
  refine ⟨([], [], [(m, (⟨1⟩ : RatCode), RatStarPoly.one ℕ)]),
    ⟨by simp, by simp, by simp⟩, ?_⟩
  dsimp [evalQuadCert]
  have h1 : GaussianRat.toComplex ⟨1, 0⟩ = 1 := by simp
  simp [hrr, h1]

/-- Archimedean rational order-unit bound on `m* m` for `m : RatStarMonom ℕ`. -/
def monomOrderBound (E : CEPresentation) : RatStarMonom ℕ → ℚ
  | [] => 1
  | (n, _) :: tl => ((E.genBound n).toRat + 1) ^ 2 * monomOrderBound E tl

theorem one_le_monomOrderBound (E : CEPresentation) (m : RatStarMonom ℕ) :
    1 ≤ monomOrderBound E m := by
  induction m with
  | nil => rfl
  | cons lit tl ih =>
    dsimp [monomOrderBound]
    have hgb : (0 : ℚ) ≤ (E.genBound lit.1).toRat := (E.genBound lit.1).toRat_nonneg
    have h1 : (1 : ℚ) ≤ ((E.genBound lit.1).toRat + 1) ^ 2 := by nlinarith
    nlinarith

theorem monomOrderBound_mem_CRat (E : CEPresentation) (m : RatStarMonom ℕ) :
    ((monomOrderBound E m : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
      star (RatStarPoly.monomToStarPolynomial m) * RatStarPoly.monomToStarPolynomial m ∈
        CRat E := by
  induction m with
  | nil =>
    simpa [monomOrderBound] using zero_mem_CRat E
  | cons lit tl ih =>
    rcases lit with ⟨n, b⟩
    let M : ℚ := (E.genBound n).toRat + 1
    have hgb_nn : (0 : ℚ) ≤ (E.genBound n).toRat := (E.genBound n).toRat_nonneg
    have hM_pos : (0 : ℚ) < M := by dsimp [M]; linarith
    have hM_ne_c : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hXn : (((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
        star (TauCeti.StarPolynomial.X n) * TauCeti.StarPolynomial.X n ∈ CRat E := by
      have hdiff_nn : (0 : ℚ) ≤ M ^ 2 - (E.genBound n).toRat ^ 2 := by dsimp [M]; nlinarith
      have hsum := add_mem_CRat (rat_const_mem_CRat E hdiff_nn) (genRel_mem_CRat E n)
      have hcoe : ∀ q : ℚ, GaussianRat.toComplex ⟨q, 0⟩ = ((q : ℝ) : ℂ) := fun q ↦ by simp
      have heq : (((M ^ 2 - (E.genBound n).toRat ^ 2 : ℚ) : ℝ) : ℂ) •
            (1 : TauCeti.StarPolynomial ℂ ℕ) + (genRelPoly E n).toStarPolynomial =
          (((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
            star (TauCeti.StarPolynomial.X n) * TauCeti.StarPolynomial.X n := by
        simp only [genRelPoly, RatStarPoly.toStarPolynomial_sub,
          RatStarPoly.toStarPolynomial_const, RatStarPoly.toStarPolynomial_mul,
          RatStarPoly.toStarPolynomial_starVar, RatStarPoly.toStarPolynomial_var, hcoe]
        push_cast
        module
      rwa [← heq]
    have hstarXn : (((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
        TauCeti.StarPolynomial.X n * star (TauCeti.StarPolynomial.X n) ∈ CRat E := by
      let Z : RatStarPoly ℕ :=
        RatStarPoly.sub (RatStarPoly.const ⟨M ^ 2, 0⟩)
          (RatStarPoly.mul (RatStarPoly.var n) (RatStarPoly.starVar n))
      have hZ_eq : Z.toStarPolynomial =
          (((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
            TauCeti.StarPolynomial.X n * star (TauCeti.StarPolynomial.X n) := by
        simp only [Z, RatStarPoly.toStarPolynomial_sub, RatStarPoly.toStarPolynomial_const,
          RatStarPoly.toStarPolynomial_mul, RatStarPoly.toStarPolynomial_var,
          RatStarPoly.toStarPolynomial_starVar]
        congr 2
        simp
      have hterm1 : TauCeti.StarPolynomial.X n *
          ((((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
            star (TauCeti.StarPolynomial.X n) * TauCeti.StarPolynomial.X n) *
          star (TauCeti.StarPolynomial.X n) ∈ CRat E := by
        simpa using conj_mem_CRat (RatStarPoly.starVar n) hXn
      have hterm2 : star Z.toStarPolynomial * Z.toStarPolynomial ∈ CRat E := sos_mem_CRat E Z
      have hinv_nn : (0 : ℚ) ≤ (M ^ 2)⁻¹ := by positivity
      have hscaled := rat_smul_mem_CRat hinv_nn (add_mem_CRat hterm1 hterm2)
      have hid : ((((M ^ 2)⁻¹ : ℚ) : ℝ) : ℂ) •
          (TauCeti.StarPolynomial.X n *
              ((((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
                star (TauCeti.StarPolynomial.X n) * TauCeti.StarPolynomial.X n) *
              star (TauCeti.StarPolynomial.X n) +
            star Z.toStarPolynomial * Z.toStarPolynomial) =
          (((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
            TauCeti.StarPolynomial.X n * star (TauCeti.StarPolynomial.X n) := by
        rw [hZ_eq]
        simp only [star_sub, star_smul, star_one, star_mul, star_star, Complex.star_def,
          Complex.conj_ofReal]
        let Y := TauCeti.StarPolynomial.X (R := ℂ) n
        change ((((M ^ 2)⁻¹ : ℚ) : ℝ) : ℂ) •
            (Y * ((((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) - star Y * Y) *
                star Y +
              ((((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) - Y * star Y) *
                ((((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) - Y * star Y)) =
          ((((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) - Y * star Y)
        simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub,
          smul_smul, mul_one, one_mul, mul_assoc]
        have hcancel :
            ((((M ^ 2 : ℚ) : ℝ) : ℂ) • (Y * star Y) - Y * (star Y * (Y * star Y))) +
              (((((M ^ 2 : ℚ) : ℝ) : ℂ) * (((M ^ 2 : ℚ) : ℝ) : ℂ)) •
                  (1 : TauCeti.StarPolynomial ℂ ℕ) -
                (((M ^ 2 : ℚ) : ℝ) : ℂ) • (Y * star Y) -
                ((((M ^ 2 : ℚ) : ℝ) : ℂ) • (Y * star Y) -
                  Y * (star Y * (Y * star Y)))) =
              ((((M ^ 2 : ℚ) : ℝ) : ℂ) * (((M ^ 2 : ℚ) : ℝ) : ℂ)) •
                (1 : TauCeti.StarPolynomial ℂ ℕ) -
              (((M ^ 2 : ℚ) : ℝ) : ℂ) • (Y * star Y) := by abel
        rw [hcancel, smul_sub, smul_smul, smul_smul]
        have hinv1 : ((((M ^ 2)⁻¹ : ℚ) : ℝ) : ℂ) *
            ((((M ^ 2 : ℚ) : ℝ) : ℂ) * (((M ^ 2 : ℚ) : ℝ) : ℂ)) =
            (((M ^ 2 : ℚ) : ℝ) : ℂ) := by
          push_cast; field_simp [hM_ne_c]
        have hinv2 : ((((M ^ 2)⁻¹ : ℚ) : ℝ) : ℂ) * (((M ^ 2 : ℚ) : ℝ) : ℂ) = 1 := by
          push_cast; field_simp [hM_ne_c]
        rw [hinv1, hinv2, one_smul]
      rwa [← hid]
    let tlPoly : RatStarPoly ℕ := [(1, tl)]
    have htl_eq : tlPoly.toStarPolynomial = RatStarPoly.monomToStarPolynomial tl := by
      have h1 : GaussianRat.toComplex 1 = 1 := map_one _
      simp [tlPoly, h1]
    have hL : (((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
        star (if b then star (TauCeti.StarPolynomial.X n) else TauCeti.StarPolynomial.X n) *
          (if b then star (TauCeti.StarPolynomial.X n) else TauCeti.StarPolynomial.X n) ∈
        CRat E := by
      cases b
      · simpa using hXn
      · simpa using hstarXn
    have hpart1 := rat_smul_mem_CRat (show 0 ≤ M ^ 2 by positivity) ih
    have hpart2 : star tlPoly.toStarPolynomial *
        ((((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
          star (if b then star (TauCeti.StarPolynomial.X n) else TauCeti.StarPolynomial.X n) *
            (if b then star (TauCeti.StarPolynomial.X n) else TauCeti.StarPolynomial.X n)) *
        tlPoly.toStarPolynomial ∈ CRat E := conj_mem_CRat tlPoly hL
    have hcomb := add_mem_CRat hpart1 hpart2
    have hcomb_eq :
        (((M ^ 2 : ℚ) : ℝ) : ℂ) •
            (((monomOrderBound E tl : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
              star (RatStarPoly.monomToStarPolynomial tl) *
                RatStarPoly.monomToStarPolynomial tl) +
          star tlPoly.toStarPolynomial *
            ((((M ^ 2 : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
              star (if b then star (TauCeti.StarPolynomial.X n)
                    else TauCeti.StarPolynomial.X n) *
                (if b then star (TauCeti.StarPolynomial.X n)
                 else TauCeti.StarPolynomial.X n)) *
            tlPoly.toStarPolynomial =
          ((monomOrderBound E ((n, b) :: tl) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
            star (RatStarPoly.monomToStarPolynomial ((n, b) :: tl)) *
              RatStarPoly.monomToStarPolynomial ((n, b) :: tl) := by
      rw [htl_eq]
      have hcons : RatStarPoly.monomToStarPolynomial ((n, b) :: tl) =
          (if b then star (TauCeti.StarPolynomial.X n) else TauCeti.StarPolynomial.X n) *
            RatStarPoly.monomToStarPolynomial tl := by
        cases b <;> simp
      rw [hcons]
      dsimp [monomOrderBound, M]
      push_cast
      simp only [smul_sub, mul_sub, sub_mul, star_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, mul_one, mul_assoc]
      abel
    rwa [← hcomb_eq]

private def ratPolyOrderBound (E : CEPresentation) (D : RatStarPoly ℕ) : ℚ :=
  (D.map fun t ↦ (|t.1.re| + |t.1.im|) * (monomOrderBound E t.2 + 1)).sum

private lemma ratPolyOrderBound_add_sym_mem_CRat (E : CEPresentation) (D : RatStarPoly ℕ) :
    ((ratPolyOrderBound E D : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) +
      (((2⁻¹ : ℝ) : ℂ) • (D.toStarPolynomial + star D.toStarPolynomial)) ∈ CRat E := by
  induction D with
  | nil =>
    simpa [ratPolyOrderBound] using zero_mem_CRat E
  | cons hd tl ih =>
    rcases hd with ⟨z, m⟩
    have hrob_cons : ratPolyOrderBound E ((z, m) :: tl) =
        (|z.re| + |z.im|) * (monomOrderBound E m + 1) + ratPolyOrderBound E tl := rfl
    rw [hrob_cons]
    simp only [Rat.cast_add, Complex.ofReal_add, add_smul, RatStarPoly.toStarPolynomial_cons,
      star_add, smul_add]
    suffices hhead :
        ((((|z.re| + |z.im|) * (monomOrderBound E m + 1) : ℚ) : ℝ) : ℂ) •
            (1 : TauCeti.StarPolynomial ℂ ℕ) +
          (((2⁻¹ : ℝ) : ℂ) •
            ((GaussianRat.toComplex z) • RatStarPoly.monomToStarPolynomial m +
              star ((GaussianRat.toComplex z) • RatStarPoly.monomToStarPolynomial m))) ∈ CRat E by
      have hsum := add_mem_CRat hhead ih
      convert hsum using 1
      simp only [smul_add]
      abel
    let M_m : ℚ := monomOrderBound E m
    have hM_nn : (0 : ℚ) ≤ M_m + 1 := by
      have := one_le_monomOrderBound E m; dsimp [M_m]; linarith
    let W := RatStarPoly.monomToStarPolynomial m
    have hre_part : ((((|z.re| * (M_m + 1) : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ)) +
        (((2⁻¹ : ℝ) : ℂ) • (((z.re : ℂ) • W) + star ((z.re : ℂ) • W))) ∈ CRat E := by
      let sgn : GaussianRat := if 0 ≤ z.re then 1 else -1
      let P_sgn : RatStarPoly ℕ := RatStarPoly.add (RatStarPoly.one ℕ) [(sgn, m)]
      have hsos := rat_smul_mem_CRat (show (0 : ℚ) ≤ |z.re| / 2 by positivity)
        (sos_mem_CRat E P_sgn)
      have hmb := rat_smul_mem_CRat (show (0 : ℚ) ≤ |z.re| / 2 by positivity)
        (monomOrderBound_mem_CRat E m)
      have hpad := rat_const_mem_CRat E (show (0 : ℚ) ≤ |z.re| * (M_m + 1) / 2 by positivity)
      have htot := add_mem_CRat (add_mem_CRat hsos hmb) hpad
      convert htot using 1
      by_cases hz : 0 ≤ z.re
      · have habs : |z.re| = z.re := abs_of_nonneg hz
        simp only [P_sgn, sgn, ite_eq_left hz, RatStarPoly.toStarPolynomial_add,
          RatStarPoly.toStarPolynomial_one, RatStarPoly.toStarPolynomial_cons,
          RatStarPoly.toStarPolynomial_nil, add_zero, map_one, one_smul, habs]
        simp only [star_add, star_one, star_smul, Complex.star_def, map_ratCast,
          add_mul, mul_add, one_mul, mul_one, smul_add, smul_sub, smul_smul]
        push_cast; module
      · have habs : |z.re| = -z.re := abs_of_neg (not_le.mp hz)
        simp only [P_sgn, sgn, ite_eq_right hz, RatStarPoly.toStarPolynomial_add,
          RatStarPoly.toStarPolynomial_one, RatStarPoly.toStarPolynomial_cons,
          RatStarPoly.toStarPolynomial_nil, add_zero, map_neg, map_one, neg_smul, one_smul, habs]
        simp only [star_add, star_one, star_neg, star_smul, Complex.star_def,
          map_ratCast, add_mul, mul_add, one_mul, mul_one, neg_mul, mul_neg,
          smul_add, smul_sub, smul_smul]
        push_cast; module
    have him_part : ((((|z.im| * (M_m + 1) : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ)) +
        (((2⁻¹ : ℝ) : ℂ) •
          ((((z.im : ℂ) * Complex.I) • W) + star (((z.im : ℂ) * Complex.I) • W))) ∈ CRat E := by
      let sgn : GaussianRat := if 0 ≤ z.im then ⟨0, 1⟩ else ⟨0, -1⟩
      let P_sgn : RatStarPoly ℕ := RatStarPoly.add (RatStarPoly.one ℕ) [(sgn, m)]
      have hsos := rat_smul_mem_CRat (show (0 : ℚ) ≤ |z.im| / 2 by positivity)
        (sos_mem_CRat E P_sgn)
      have hmb := rat_smul_mem_CRat (show (0 : ℚ) ≤ |z.im| / 2 by positivity)
        (monomOrderBound_mem_CRat E m)
      have hpad := rat_const_mem_CRat E (show (0 : ℚ) ≤ |z.im| * (M_m + 1) / 2 by positivity)
      have htot := add_mem_CRat (add_mem_CRat hsos hmb) hpad
      convert htot using 1
      by_cases hz : 0 ≤ z.im
      · have habs : |z.im| = z.im := abs_of_nonneg hz
        have hsgn_c : GaussianRat.toComplex ⟨0, 1⟩ = Complex.I := by simp
        simp only [P_sgn, sgn, ite_eq_left hz, RatStarPoly.toStarPolynomial_add,
          RatStarPoly.toStarPolynomial_one, RatStarPoly.toStarPolynomial_cons,
          RatStarPoly.toStarPolynomial_nil, add_zero, hsgn_c, habs]
        simp only [star_add, star_one, star_smul, star_mul, Complex.star_def,
          map_ratCast, Complex.conj_I, add_mul, mul_add, one_mul, mul_one,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, neg_mul, mul_neg,
          Complex.I_mul_I, neg_neg, one_smul, smul_add, smul_sub]
        push_cast; module
      · have habs : |z.im| = -z.im := abs_of_neg (not_le.mp hz)
        have hsgn_c : GaussianRat.toComplex ⟨0, -1⟩ = -Complex.I := by simp
        simp only [P_sgn, sgn, ite_eq_right hz, RatStarPoly.toStarPolynomial_add,
          RatStarPoly.toStarPolynomial_one, RatStarPoly.toStarPolynomial_cons,
          RatStarPoly.toStarPolynomial_nil, add_zero, hsgn_c, habs]
        simp only [star_add, star_one, star_smul, star_mul, star_neg, Complex.star_def,
          map_ratCast, Complex.conj_I, add_mul, mul_add, one_mul, mul_one,
          Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, neg_mul, mul_neg,
          Complex.I_mul_I, neg_neg, one_smul, smul_add, smul_sub]
        push_cast; module
    have hboth := add_mem_CRat hre_part him_part
    convert hboth using 1
    rw [GaussianRat.toComplex_eq z]
    simp only [add_smul, star_add, smul_add]
    push_cast
    module

/-- Real quadratic-module cone `CReal E` over `StarPolynomial ℂ ℕ`. -/
inductive CReal (E : CEPresentation) : TauCeti.StarPolynomial ℂ ℕ → Prop
  | zero : CReal E 0
  | add {a b} : CReal E a → CReal E b → CReal E (a + b)
  | smul {c : ℝ} {a} : 0 ≤ c → CReal E a → CReal E ((c : ℂ) • a)
  | sos (P : TauCeti.StarPolynomial ℂ ℕ) : CReal E (star P * P)
  | gen (n : ℕ) (P : TauCeti.StarPolynomial ℂ ℕ) :
      CReal E (star P * (genRelPoly E n).toStarPolynomial * P)
  | enum {m : ℕ} {rr : RatCStarRelation ℕ} (hrr : E.relEnum m = some rr)
      (P : TauCeti.StarPolynomial ℂ ℕ) :
      CReal E (star P * (enumRelPoly rr).toStarPolynomial * P)

theorem CReal_of_CRat {E : CEPresentation} {P : TauCeti.StarPolynomial ℂ ℕ}
    (hP : P ∈ CRat E) : CReal E P := by
  obtain ⟨⟨L₁, L₂, L₃⟩, ⟨h1, h2, h3⟩, rfl⟩ := hP
  have hrat_c : ∀ w : ℚ, GaussianRat.toComplex ⟨w, 0⟩ = ((w : ℝ) : ℂ) := fun w ↦ by simp
  dsimp [evalQuadCert]
  simp only [RatStarPoly.toStarPolynomial_add]
  refine CReal.add ?_ (CReal.add ?_ ?_)
  · clear h2 h3
    induction L₁ with
    | nil => rw [List.foldr_nil, RatStarPoly.toStarPolynomial_nil]; exact CReal.zero
    | cons ws tl ih =>
      simp only [List.foldr_cons, RatStarPoly.toStarPolynomial_add,
        RatStarPoly.toStarPolynomial_smul, RatStarPoly.toStarPolynomial_mul,
        RatStarPoly.toStarPolynomial_starPoly, hrat_c]
      exact CReal.add (CReal.smul (by exact_mod_cast h1 ws List.mem_cons_self) (CReal.sos _))
        (ih fun x hx ↦ h1 x (List.mem_cons_of_mem ws hx))
  · clear h1 h3
    induction L₂ with
    | nil => rw [List.foldr_nil, RatStarPoly.toStarPolynomial_nil]; exact CReal.zero
    | cons nwc tl ih =>
      simp only [List.foldr_cons, RatStarPoly.toStarPolynomial_add,
        RatStarPoly.toStarPolynomial_smul, RatStarPoly.toStarPolynomial_mul,
        RatStarPoly.toStarPolynomial_starPoly, hrat_c]
      exact CReal.add (CReal.smul (by exact_mod_cast h2 nwc List.mem_cons_self)
        (CReal.gen nwc.1 _)) (ih fun x hx ↦ h2 x (List.mem_cons_of_mem nwc hx))
  · clear h1 h2
    induction L₃ with
    | nil => rw [List.foldr_nil, RatStarPoly.toStarPolynomial_nil]; exact CReal.zero
    | cons mwc tl ih =>
      dsimp only [List.foldr_cons]
      have ihtl := ih fun x hx ↦ h3 x (List.mem_cons_of_mem mwc hx)
      cases hrr : E.relEnum mwc.1 with
      | none => dsimp only; exact ihtl
      | some rr =>
        dsimp only
        simp only [RatStarPoly.toStarPolynomial_add, RatStarPoly.toStarPolynomial_smul,
          RatStarPoly.toStarPolynomial_mul, RatStarPoly.toStarPolynomial_starPoly, hrat_c]
        exact CReal.add (CReal.smul (by exact_mod_cast h3 mwc List.mem_cons_self)
          (CReal.enum hrr _)) ihtl

theorem CReal_isSelfAdjoint {E : CEPresentation} {P : TauCeti.StarPolynomial ℂ ℕ}
    (hP : CReal E P) : IsSelfAdjoint P := by
  induction hP with
  | zero => exact IsSelfAdjoint.zero _
  | add _ _ ha hb => exact ha.add hb
  | smul _ _ ha =>
    rw [IsSelfAdjoint, star_smul, ha.star_eq, Complex.star_def, Complex.conj_ofReal]
  | sos Q => exact .star_mul_self Q
  | gen n Q =>
    have hg : IsSelfAdjoint (genRelPoly E n).toStarPolynomial := by
      simp only [IsSelfAdjoint, genRelPoly, RatStarPoly.toStarPolynomial_sub,
        RatStarPoly.toStarPolynomial_const, RatStarPoly.toStarPolynomial_mul,
        RatStarPoly.toStarPolynomial_starVar, RatStarPoly.toStarPolynomial_var,
        star_sub, star_smul, star_one, star_mul, star_star]
      congr 2; simp
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, hg.star_eq, mul_assoc]
  | @enum m rr hrr Q =>
    have he : IsSelfAdjoint (enumRelPoly rr).toStarPolynomial := by
      simp only [IsSelfAdjoint, enumRelPoly, RatStarPoly.toStarPolynomial_sub,
        RatStarPoly.toStarPolynomial_const, RatStarPoly.toStarPolynomial_mul,
        RatStarPoly.toStarPolynomial_starPoly, star_sub, star_smul, star_one, star_mul,
        star_star]
      congr 2; simp
    rw [IsSelfAdjoint, star_mul, star_mul, star_star, he.star_eq, mul_assoc]

private lemma coeff_smul_eq (c : ℂ) (f : MonoidAlgebra ℂ (FreeMonoid (ℕ × Bool))) :
    (c • f).coeff = c • f.coeff := by
  ext m; exact MonoidAlgebra.coeff_smul_apply c f m

private lemma coeff_single_eq (m : FreeMonoid (ℕ × Bool)) (c : ℂ) :
    (MonoidAlgebra.single m c).coeff = Finsupp.single m c := by
  ext w; simp

private lemma finsupp_sum_norm_add_le {α : Type*} (f g : α →₀ ℂ) :
    ((f + g).sum fun _ c ↦ ‖c‖) ≤ (f.sum fun _ c ↦ ‖c‖) + (g.sum fun _ c ↦ ‖c‖) := by
  classical
  rw [Finsupp.sum_of_support_subset (f + g) Finsupp.support_add _ (fun _ _ ↦ norm_zero),
    Finsupp.sum_of_support_subset f Finset.subset_union_left _ (fun _ _ ↦ norm_zero),
    Finsupp.sum_of_support_subset g Finset.subset_union_right _ (fun _ _ ↦ norm_zero),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ ↦ norm_add_le (f m) (g m)

private lemma finsupp_sum_norm_finset_sum_le {α β : Type*} (s : Finset β) (F : β → α →₀ ℂ) :
    ((∑ b ∈ s, F b).sum fun _ c ↦ ‖c‖) ≤ ∑ b ∈ s, ((F b).sum fun _ c ↦ ‖c‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    rw [Finset.sum_insert hbs, Finset.sum_insert hbs]
    exact (finsupp_sum_norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma finsupp_sum_norm_finsuppSum_le {α β γ : Type*} [Zero γ]
    (f : β →₀ γ) (G : β → γ → α →₀ ℂ) :
    ((f.sum G).sum fun _ c ↦ ‖c‖) ≤ f.sum fun b x ↦ ((G b x).sum fun _ c ↦ ‖c‖) :=
  finsupp_sum_norm_finset_sum_le f.support (fun b ↦ G b (f b))

private noncomputable def polyL1Norm (P : TauCeti.StarPolynomial ℂ ℕ) : ℝ :=
  (RatStarPoly.starPolyToMonoidAlg P).coeff.sum fun _ c ↦ ‖c‖

private lemma polyL1Norm_nonneg (P : TauCeti.StarPolynomial ℂ ℕ) : 0 ≤ polyL1Norm P :=
  Finsupp.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma polyL1Norm_zero : polyL1Norm 0 = 0 := by simp [polyL1Norm]

private lemma polyL1Norm_add_le (P Q : TauCeti.StarPolynomial ℂ ℕ) :
    polyL1Norm (P + Q) ≤ polyL1Norm P + polyL1Norm Q := by
  dsimp [polyL1Norm]
  rw [map_add, MonoidAlgebra.coeff_add]
  exact finsupp_sum_norm_add_le _ _

private lemma polyL1Norm_smul (c : ℂ) (P : TauCeti.StarPolynomial ℂ ℕ) :
    polyL1Norm (c • P) = ‖c‖ * polyL1Norm P := by
  dsimp [polyL1Norm]
  rw [map_smul, coeff_smul_eq, Finsupp.mul_sum]
  refine (Finsupp.sum_smul_index' (fun _ ↦ norm_zero)).trans ?_
  exact Finsupp.sum_congr fun _ _ ↦ norm_smul c _

private lemma polyL1Norm_mul_le (P Q : TauCeti.StarPolynomial ℂ ℕ) :
    polyL1Norm (P * Q) ≤ polyL1Norm P * polyL1Norm Q := by
  dsimp [polyL1Norm]
  rw [map_mul]
  let f := RatStarPoly.starPolyToMonoidAlg P
  let g := RatStarPoly.starPolyToMonoidAlg Q
  change (f * g).coeff.sum (fun _ c ↦ ‖c‖) ≤
    (f.coeff.sum fun _ c ↦ ‖c‖) * (g.coeff.sum fun _ c ↦ ‖c‖)
  rw [MonoidAlgebra.mul_def, MonoidAlgebra.coeff_finsuppSum]
  refine (finsupp_sum_norm_finsuppSum_le _ _).trans ?_
  rw [Finsupp.sum_mul]
  refine Finsupp.sum_le_sum fun m₁ _ ↦ ?_
  rw [MonoidAlgebra.coeff_finsuppSum]
  refine (finsupp_sum_norm_finsuppSum_le _ _).trans ?_
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_le_sum fun m₂ _ ↦ ?_
  rw [coeff_single_eq, Finsupp.sum_single_index (h := fun _ c ↦ ‖c‖) norm_zero, norm_mul]

private lemma polyL1Norm_star (P : TauCeti.StarPolynomial ℂ ℕ) :
    polyL1Norm (star P) = polyL1Norm P := by
  suffices ∀ Q : TauCeti.StarPolynomial ℂ ℕ, polyL1Norm (star Q) ≤ polyL1Norm Q from
    le_antisymm (this P) (by simpa using this (star P))
  intro Q
  have hQ_eq : Q = (RatStarPoly.starPolyToMonoidAlg Q).coeff.sum
      (fun m c ↦ c • RatStarPoly.monomToStarPolynomial m.toList) := by
    apply RatStarPoly.starPolyToMonoidAlg_injective
    rw [map_finsuppSum, ← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_finsuppSum]
    conv_lhs => rw [← Finsupp.sum_single (RatStarPoly.starPolyToMonoidAlg Q).coeff]
    refine Finsupp.sum_congr fun m _ ↦ ?_
    rw [map_smul, RatStarPoly.starPolyToMonoidAlg_monom, FreeMonoid.ofList_toList,
      coeff_smul_eq, coeff_single_eq]
    ext w
    simp
  conv_lhs => rw [hQ_eq]
  rw [star_finsuppSum]
  have hsum_le : ∀ (s : Finset (FreeMonoid (ℕ × Bool)))
      (F : FreeMonoid (ℕ × Bool) → TauCeti.StarPolynomial ℂ ℕ),
      polyL1Norm (∑ m ∈ s, F m) ≤ ∑ m ∈ s, polyL1Norm (F m) := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty => simp [polyL1Norm_zero]
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      exact (polyL1Norm_add_le _ _).trans (add_le_add le_rfl ih)
  refine (hsum_le _ _).trans ?_
  refine Finset.sum_le_sum fun m _ ↦ ?_
  simp only [Pi.star_apply]
  rw [star_smul, polyL1Norm_smul, norm_star, ← RatStarPoly.monomToStarPolynomial_reverse_not]
  dsimp [polyL1Norm]
  rw [RatStarPoly.starPolyToMonoidAlg_monom, coeff_single_eq,
    Finsupp.sum_single_index (h := fun _ c ↦ ‖c‖) norm_zero, norm_one, mul_one]

private lemma exists_ratStarPoly_same_support_near (P : TauCeti.StarPolynomial ℂ ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : RatStarPoly ℕ,
      (∀ t ∈ q, FreeMonoid.ofList t.2 ∈ (RatStarPoly.starPolyToMonoidAlg P).coeff.support) ∧
      polyL1Norm (P - q.toStarPolynomial) < ε := by
  classical
  let f : FreeMonoid (ℕ × Bool) →₀ ℂ := (RatStarPoly.starPolyToMonoidAlg P).coeff
  let suppList : List (FreeMonoid (ℕ × Bool)) := f.support.toList
  have hP_sum :
      P = (suppList.map fun m ↦ (f m) • RatStarPoly.monomToStarPolynomial m.toList).sum := by
    apply RatStarPoly.starPolyToMonoidAlg_injective
    rw [map_list_sum, List.map_map, ← MonoidAlgebra.coeff_inj]
    ext w
    simp only [Function.comp_def, map_smul, RatStarPoly.starPolyToMonoidAlg_monom,
      FreeMonoid.ofList_toList]
    have hsum_app : ∀ L : List (FreeMonoid (ℕ × Bool)),
        ((L.map fun m ↦ (f m) • MonoidAlgebra.single m (1 : ℂ)).sum).coeff w =
          ((L.filter (· = w)).map f).sum := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply,
          MonoidAlgebra.coeff_smul_apply, coeff_single_eq, Finsupp.single_apply, smul_eq_mul, ih,
          List.filter_cons]
        by_cases h : hd = w <;> simp [h]
    rw [hsum_app]
    by_cases hw : w ∈ f.support
    · have hfilt_gen : ∀ L : List (FreeMonoid (ℕ × Bool)),
          L.Nodup → w ∈ L → L.filter (· = w) = [w] := by
        intro L hnd hm
        induction L with
        | nil => simp at hm
        | cons hd tl ih =>
          rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_tl⟩
          rcases List.mem_cons.mp hm with rfl | htl
          · simp only [List.filter_cons, decide_true, ↓reduceIte]
            congr 1
            rw [List.filter_eq_nil_iff]
            intro x hx heq
            simp only [decide_eq_true_eq] at heq
            subst heq
            exact hnot hx
          · have hne : hd ≠ w := fun h ↦ hnot (h ▸ htl)
            simp [hne, ih hnd_tl htl]
      have hfilt := hfilt_gen suppList (Finset.nodup_toList _) (Finset.mem_toList.mpr hw)
      simp [hfilt, f]
    · have hfw : f w = 0 := Finsupp.notMem_support_iff.mp hw
      have hfilt : suppList.filter (· = w) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx heq
        simp only [decide_eq_true_eq] at heq
        subst heq
        exact hw (Finset.mem_toList.mp hx)
      rw [hfilt, List.map_nil, List.sum_nil]
      exact hfw
  let N : ℝ := (suppList.length : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hex_z : ∀ m : FreeMonoid (ℕ × Bool),
      ∃ z : GaussianRat, ‖f m - GaussianRat.toComplex z‖ < ε / N := fun m ↦ by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp
      (GaussianRat.denseRange_toComplex (f m)) (ε / N) (div_pos hε hN_pos)
    exact ⟨z, by simpa [dist_eq_norm] using hz⟩
  let q : RatStarPoly ℕ := suppList.map fun m ↦ ((hex_z m).choose, m.toList)
  refine ⟨q, ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨m, hm, rfl⟩
    rw [FreeMonoid.ofList_toList]
    exact Finset.mem_toList.mp hm
  · rw [hP_sum]
    have hdiff :
        (suppList.map fun m ↦ (f m) • RatStarPoly.monomToStarPolynomial m.toList).sum -
          q.toStarPolynomial =
        (suppList.map fun m ↦
          (f m - GaussianRat.toComplex (hex_z m).choose) •
            RatStarPoly.monomToStarPolynomial m.toList).sum := by
      dsimp [q]
      clear hP_sum
      induction suppList with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, RatStarPoly.toStarPolynomial_cons]
        rw [← ih, sub_smul]
        abel
    rw [hdiff]
    have hbound : ∀ L : List (FreeMonoid (ℕ × Bool)),
        polyL1Norm (L.map fun m ↦
          (f m - GaussianRat.toComplex (hex_z m).choose) •
            RatStarPoly.monomToStarPolynomial m.toList).sum ≤
          (L.length : ℝ) * (ε / N) := by
      intro L
      induction L with
      | nil => simp [polyL1Norm_zero]
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
        refine (polyL1Norm_add_le _ _).trans ?_
        rw [polyL1Norm_smul]
        have hmon1 : polyL1Norm (RatStarPoly.monomToStarPolynomial hd.toList) ≤ 1 := by
          dsimp [polyL1Norm]
          rw [RatStarPoly.starPolyToMonoidAlg_monom, coeff_single_eq,
            Finsupp.sum_single_index (h := fun _ c ↦ ‖c‖) norm_zero, norm_one]
        have h1 : ‖f hd - GaussianRat.toComplex (hex_z hd).choose‖ *
            polyL1Norm (RatStarPoly.monomToStarPolynomial hd.toList) ≤ ε / N := by
          calc
            ‖f hd - GaussianRat.toComplex (hex_z hd).choose‖ *
                polyL1Norm (RatStarPoly.monomToStarPolynomial hd.toList)
                ≤ ‖f hd - GaussianRat.toComplex (hex_z hd).choose‖ * 1 :=
                  mul_le_mul_of_nonneg_left hmon1 (norm_nonneg _)
            _ ≤ ε / N := by linarith [(hex_z hd).choose_spec]
        linarith
    calc
      polyL1Norm (suppList.map fun m ↦
          (f m - GaussianRat.toComplex (hex_z m).choose) •
            RatStarPoly.monomToStarPolynomial m.toList).sum
          ≤ (suppList.length : ℝ) * (ε / N) := hbound suppList
      _ < N * (ε / N) := mul_lt_mul_of_pos_right (by dsimp [N]; linarith) (div_pos hε hN_pos)
      _ = ε := mul_div_cancel₀ ε hN_pos.ne'

private lemma conj_CRat_near {E : CEPresentation} (G : RatStarPoly ℕ)
    (hG : G.toStarPolynomial ∈ CRat E) (Q : TauCeti.StarPolynomial ℂ ℕ) :
    ∃ S : Finset (FreeMonoid (ℕ × Bool)),
      ∀ {ε : ℝ}, 0 < ε →
        ∃ R : RatStarPoly ℕ, R.toStarPolynomial ∈ CRat E ∧
          (∀ t ∈ R, FreeMonoid.ofList t.2 ∈ S) ∧
          polyL1Norm (star Q * G.toStarPolynomial * Q - R.toStarPolynomial) < ε := by
  classical
  let suppOf (X : TauCeti.StarPolynomial ℂ ℕ) : Finset (FreeMonoid (ℕ × Bool)) :=
    (RatStarPoly.starPolyToMonoidAlg X).coeff.support
  let revMon (m : FreeMonoid (ℕ × Bool)) : FreeMonoid (ℕ × Bool) :=
    FreeMonoid.ofList (m.toList.reverse.map fun lit ↦ (lit.1, !lit.2))
  let mulSet (A B : Finset (FreeMonoid (ℕ × Bool))) : Finset (FreeMonoid (ℕ × Bool)) :=
    (A ×ˢ B).image fun p ↦ p.1 * p.2
  let SG : Finset (FreeMonoid (ℕ × Bool)) := (G.map fun t ↦ FreeMonoid.ofList t.2).toFinset
  refine ⟨mulSet (mulSet ((suppOf Q).image revMon) SG) (suppOf Q), fun {ε} hε ↦ ?_⟩
  let MG : ℝ := polyL1Norm G.toStarPolynomial + 1
  let M : ℝ := (2 * polyL1Norm Q + 2) * MG
  have hMG_pos : 0 < MG := by linarith [polyL1Norm_nonneg G.toStarPolynomial]
  have hM_pos : 0 < M := mul_pos (by linarith [polyL1Norm_nonneg Q]) hMG_pos
  obtain ⟨q, hq_supp, hq_err⟩ := exists_ratStarPoly_same_support_near Q
    (show 0 < min 1 (ε / M) by positivity)
  have hq_1 : polyL1Norm (Q - q.toStarPolynomial) < 1 := hq_err.trans_le (min_le_left _ _)
  have hq_ε : polyL1Norm (Q - q.toStarPolynomial) < ε / M := hq_err.trans_le (min_le_right _ _)
  have hq_norm : polyL1Norm q.toStarPolynomial ≤ polyL1Norm Q + 1 := by
    have hsplit : q.toStarPolynomial = Q + (-1 : ℂ) • (Q - q.toStarPolynomial) := by module
    calc
      polyL1Norm q.toStarPolynomial
          = polyL1Norm (Q + (-1 : ℂ) • (Q - q.toStarPolynomial)) := congrArg polyL1Norm hsplit
      _ ≤ polyL1Norm Q + polyL1Norm ((-1 : ℂ) • (Q - q.toStarPolynomial)) := polyL1Norm_add_le _ _
      _ ≤ polyL1Norm Q + 1 := by
        rw [polyL1Norm_smul, norm_neg, norm_one, one_mul]; linarith
  refine ⟨RatStarPoly.mul (RatStarPoly.mul (RatStarPoly.starPoly q) G) q,
    by simpa using conj_mem_CRat q hG, ?_, ?_⟩
  · intro t ht
    rcases RatStarPoly.mem_mul_iff.mp ht with ⟨t₁₂, ht₁₂, s₂, hs₂, rfl⟩
    rcases RatStarPoly.mem_mul_iff.mp ht₁₂ with ⟨t₁, ht₁, g, hg, rfl⟩
    rcases RatStarPoly.mem_starPoly_iff.mp ht₁ with ⟨s₁, hs₁, rfl⟩
    have hrev_s₁ : revMon (FreeMonoid.ofList s₁.2) =
        FreeMonoid.ofList (s₁.2.reverse.map fun lit ↦ (lit.1, !lit.2)) := by
      simp [revMon]
    rw [FreeMonoid.ofList_append, FreeMonoid.ofList_append, ← hrev_s₁]
    refine Finset.mem_image.mpr
      ⟨(revMon (FreeMonoid.ofList s₁.2) * FreeMonoid.ofList g.2, FreeMonoid.ofList s₂.2),
        Finset.mem_product.mpr ⟨?_, hq_supp s₂ hs₂⟩, rfl⟩
    exact Finset.mem_image.mpr ⟨(revMon (FreeMonoid.ofList s₁.2), FreeMonoid.ofList g.2),
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem revMon (hq_supp s₁ hs₁),
        List.mem_toFinset.mpr (List.mem_map_of_mem (f := fun x ↦ FreeMonoid.ofList x.2) hg)⟩,
      rfl⟩
  · simp only [RatStarPoly.toStarPolynomial_mul, RatStarPoly.toStarPolynomial_starPoly]
    have hsplit :
        star Q * G.toStarPolynomial * Q -
          star q.toStarPolynomial * G.toStarPolynomial * q.toStarPolynomial =
        star (Q - q.toStarPolynomial) * G.toStarPolynomial * Q +
          star q.toStarPolynomial * G.toStarPolynomial * (Q - q.toStarPolynomial) := by
      simp only [star_sub, sub_mul, mul_sub]
      abel
    rw [hsplit]
    refine (polyL1Norm_add_le _ _).trans_lt ?_
    have hG_le : polyL1Norm G.toStarPolynomial ≤ MG := by dsimp [MG]; linarith
    have hconj3 : ∀ A C : TauCeti.StarPolynomial ℂ ℕ,
        polyL1Norm (star A * G.toStarPolynomial * C) ≤ polyL1Norm A * MG * polyL1Norm C :=
      fun A C ↦ (polyL1Norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right
        ((polyL1Norm_mul_le _ _).trans <| by
          rw [polyL1Norm_star]
          exact mul_le_mul_of_nonneg_left hG_le (polyL1Norm_nonneg _))
        (polyL1Norm_nonneg _)
    have ht1 := hconj3 (Q - q.toStarPolynomial) Q
    have ht2 := hconj3 q.toStarPolynomial (Q - q.toStarPolynomial)
    calc
      polyL1Norm (star (Q - q.toStarPolynomial) * G.toStarPolynomial * Q) +
          polyL1Norm (star q.toStarPolynomial * G.toStarPolynomial * (Q - q.toStarPolynomial))
          ≤ (polyL1Norm Q + polyL1Norm q.toStarPolynomial) * MG *
              polyL1Norm (Q - q.toStarPolynomial) := by linarith
      _ ≤ M * polyL1Norm (Q - q.toStarPolynomial) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hMG_pos.le) (polyL1Norm_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hq_ε hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'

private lemma exists_CRat_near_CReal {E : CEPresentation} {P : TauCeti.StarPolynomial ℂ ℕ}
    (hP : CReal E P) :
    ∃ S : Finset (FreeMonoid (ℕ × Bool)),
      ∀ {ε : ℝ}, 0 < ε →
        ∃ R : RatStarPoly ℕ, R.toStarPolynomial ∈ CRat E ∧
          (∀ t ∈ R, FreeMonoid.ofList t.2 ∈ S) ∧
          polyL1Norm (P - R.toStarPolynomial) < ε := by
  classical
  induction hP with
  | zero =>
    exact ⟨∅, fun hε ↦ ⟨[], by simpa using zero_mem_CRat E, by simp,
      by simpa [polyL1Norm_zero] using hε⟩⟩
  | @add a b h₁ h₂ ih₁ ih₂ =>
    obtain ⟨S₁, hS₁⟩ := ih₁
    obtain ⟨S₂, hS₂⟩ := ih₂
    refine ⟨S₁ ∪ S₂, fun {ε} hε ↦ ?_⟩
    obtain ⟨R₁, hR₁_mem, hR₁_supp, hR₁_err⟩ := hS₁ (half_pos hε)
    obtain ⟨R₂, hR₂_mem, hR₂_supp, hR₂_err⟩ := hS₂ (half_pos hε)
    refine ⟨RatStarPoly.add R₁ R₂, by simpa using add_mem_CRat hR₁_mem hR₂_mem, ?_, ?_⟩
    · intro t ht
      rcases RatStarPoly.mem_add_iff.mp ht with h | h
      · exact Finset.mem_union_left _ (hR₁_supp t h)
      · exact Finset.mem_union_right _ (hR₂_supp t h)
    · rw [RatStarPoly.toStarPolynomial_add]
      have hsplit : (a + b) - (R₁.toStarPolynomial + R₂.toStarPolynomial) =
          (a - R₁.toStarPolynomial) + (b - R₂.toStarPolynomial) := by abel
      rw [hsplit]
      exact (polyL1Norm_add_le _ _).trans_lt ((add_lt_add hR₁_err hR₂_err).trans_eq (add_halves ε))
  | @smul c a hc ha iha =>
    obtain ⟨S, hS⟩ := iha
    refine ⟨S, fun {ε} hε ↦ ?_⟩
    let M_a : ℝ := polyL1Norm a + 2
    have hMa_pos : 0 < M_a := by linarith [polyL1Norm_nonneg a]
    obtain ⟨R, hR_mem, hR_supp, hR_err⟩ :=
      hS (show 0 < min 1 (ε / (2 * (c + 1))) by positivity)
    have hR_1 : polyL1Norm (a - R.toStarPolynomial) < 1 := hR_err.trans_le (min_le_left _ _)
    have hR_ε : polyL1Norm (a - R.toStarPolynomial) < ε / (2 * (c + 1)) :=
      hR_err.trans_le (min_le_right _ _)
    have hR_norm : polyL1Norm R.toStarPolynomial ≤ M_a := by
      have hsplit : R.toStarPolynomial = a + (R.toStarPolynomial - a) := by abel
      have hrev : polyL1Norm (R.toStarPolynomial - a) = polyL1Norm (a - R.toStarPolynomial) := by
        have : R.toStarPolynomial - a = (-1 : ℂ) • (a - R.toStarPolynomial) := by module
        rw [this, polyL1Norm_smul, norm_neg, norm_one, one_mul]
      calc
        polyL1Norm R.toStarPolynomial
            = polyL1Norm (a + (R.toStarPolynomial - a)) := congrArg polyL1Norm hsplit
        _ ≤ polyL1Norm a + polyL1Norm (R.toStarPolynomial - a) := polyL1Norm_add_le _ _
        _ ≤ polyL1Norm a + 1 := by rw [hrev]; linarith
        _ ≤ M_a := by dsimp [M_a]; linarith
    obtain ⟨_, ⟨w_raw, rfl⟩, hw_dist⟩ := Metric.mem_closure_iff.mp
      (Rat.denseRange_cast (𝕜 := ℝ) (c + ε / (4 * M_a))) (ε / (4 * M_a)) (by positivity)
    rw [Real.dist_eq] at hw_dist
    have hw_bounds := abs_lt.mp hw_dist
    have hw_pos_r : (0 : ℝ) < (w_raw : ℝ) := by linarith
    have hw_nn : (0 : ℚ) ≤ w_raw := (show (0 : ℚ) < w_raw by exact_mod_cast hw_pos_r).le
    have hquarter_pos : 0 < ε / (4 * M_a) := by positivity
    have htwo_quarter : 2 * (ε / (4 * M_a)) = ε / (2 * M_a) := by
      have := hMa_pos.ne'
      field_simp
      ring
    have hcw_lt : |c - (w_raw : ℝ)| < ε / (2 * M_a) := by
      rw [abs_lt]; constructor <;> linarith
    refine ⟨RatStarPoly.smul ⟨w_raw, 0⟩ R, ?_, ?_, ?_⟩
    · have hcoe : GaussianRat.toComplex ⟨w_raw, 0⟩ = ((w_raw : ℝ) : ℂ) := by simp
      rw [RatStarPoly.toStarPolynomial_smul, hcoe]
      exact rat_smul_mem_CRat hw_nn hR_mem
    · intro x hx
      rcases RatStarPoly.mem_smul_iff.mp hx with ⟨t, ht, rfl⟩
      exact hR_supp t ht
    · have hcoe : GaussianRat.toComplex ⟨w_raw, 0⟩ = ((w_raw : ℝ) : ℂ) := by simp
      rw [RatStarPoly.toStarPolynomial_smul, hcoe]
      have hsplit : (c : ℂ) • a - ((w_raw : ℝ) : ℂ) • R.toStarPolynomial =
          (c : ℂ) • (a - R.toStarPolynomial) +
            (((c - (w_raw : ℝ) : ℝ) : ℂ) • R.toStarPolynomial) := by
        push_cast; module
      rw [hsplit]
      refine (polyL1Norm_add_le _ _).trans_lt ?_
      rw [polyL1Norm_smul, polyL1Norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hc, Real.norm_eq_abs]
      have h1 : c * polyL1Norm (a - R.toStarPolynomial) < ε / 2 := by
        calc
          c * polyL1Norm (a - R.toStarPolynomial)
              ≤ (c + 1) * polyL1Norm (a - R.toStarPolynomial) :=
                mul_le_mul_of_nonneg_right (by linarith) (polyL1Norm_nonneg _)
          _ < (c + 1) * (ε / (2 * (c + 1))) :=
            mul_lt_mul_of_pos_left hR_ε (by linarith)
          _ = ε / 2 := by field_simp
      have h2 : |c - (w_raw : ℝ)| * polyL1Norm R.toStarPolynomial < ε / 2 := by
        calc
          |c - (w_raw : ℝ)| * polyL1Norm R.toStarPolynomial
              ≤ |c - (w_raw : ℝ)| * M_a :=
                mul_le_mul_of_nonneg_left hR_norm (abs_nonneg _)
          _ < (ε / (2 * M_a)) * M_a := mul_lt_mul_of_pos_right hcw_lt hMa_pos
          _ = ε / 2 := by field_simp
      linarith
  | sos Q =>
    simpa using conj_CRat_near (RatStarPoly.one ℕ)
      (by simpa using rat_const_mem_CRat E zero_le_one) Q
  | gen n Q =>
    exact conj_CRat_near (genRelPoly E n) (genRel_mem_CRat E n) Q
  | @enum m rr hrr Q =>
    exact conj_CRat_near (enumRelPoly rr) (enumRel_mem_CRat E hrr) Q

/-- Quantitative rounding from the real quadratic module `CReal E` to the rational certificate cone
`CRat E` with an arbitrary rational slack `δ_q > 0`. -/
theorem round_CReal_to_CRat (E : CEPresentation) (q : RatStarPoly ℕ) {c_q δ_q : ℚ}
    (hδ : 0 < δ_q)
    (hreal : CReal E ((((c_q : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
      star q.toStarPolynomial * q.toStarPolynomial)) :
    ((((c_q + δ_q : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
      star q.toStarPolynomial * q.toStarPolynomial) ∈ CRat E := by
  classical
  let L_poly : RatStarPoly ℕ :=
    RatStarPoly.sub (RatStarPoly.const ⟨c_q, 0⟩)
      (RatStarPoly.mul (RatStarPoly.starPoly q) q)
  have hL_eq : L_poly.toStarPolynomial =
      ((((c_q : ℚ) : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) -
        star q.toStarPolynomial * q.toStarPolynomial) := by
    simp only [L_poly, RatStarPoly.toStarPolynomial_sub, RatStarPoly.toStarPolynomial_const,
      RatStarPoly.toStarPolynomial_mul, RatStarPoly.toStarPolynomial_starPoly]
    congr 2; simp
  rw [← hL_eq] at hreal
  obtain ⟨S, hS⟩ := exists_CRat_near_CReal hreal
  let SL : Finset (FreeMonoid (ℕ × Bool)) :=
    (L_poly.map fun t ↦ FreeMonoid.ofList t.2).toFinset
  let T : List (FreeMonoid (ℕ × Bool)) := (S ∪ SL).toList
  let K_max : ℝ := ((T.map fun m ↦ ((monomOrderBound E m.toList + 1 : ℚ) : ℝ)).sum) + 1
  have hK_pos : 0 < K_max := by
    have hnn : ∀ L : List (FreeMonoid (ℕ × Bool)),
        0 ≤ (L.map fun m ↦ ((monomOrderBound E m.toList + 1 : ℚ) : ℝ)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : (0 : ℚ) ≤ monomOrderBound E hd.toList + 1 := by
          have := one_le_monomOrderBound E hd.toList; linarith
        exact add_nonneg (by exact_mod_cast h1) ih
    have := hnn T
    dsimp [K_max]; linarith
  have hδ_r : (0 : ℝ) < (δ_q : ℝ) := by exact_mod_cast hδ
  obtain ⟨R, hR_mem, hR_supp, hR_err⟩ := hS (show 0 < (δ_q : ℝ) / (4 * K_max) by positivity)
  let D_raw : RatStarPoly ℕ := RatStarPoly.sub L_poly R
  let D_canon : RatStarPoly ℕ :=
    T.map fun m ↦ (RatStarPoly.monomCoeff m.toList D_raw, m.toList)
  have hD_eq : D_canon.toStarPolynomial = D_raw.toStarPolynomial := by
    rw [RatStarPoly.toStarPolynomial_eq_iff]
    intro m hm_unused
    clear hm_unused
    by_cases hmT : FreeMonoid.ofList m ∈ T
    · have hmem_eq : ∀ L : List (FreeMonoid (ℕ × Bool)),
          L.Nodup → FreeMonoid.ofList m ∈ L →
          RatStarPoly.monomCoeff m
            (L.map fun w ↦ (RatStarPoly.monomCoeff w.toList D_raw, w.toList)) =
            RatStarPoly.monomCoeff m D_raw := by
        intro L hnodup hmL
        induction L with
        | nil => simp at hmL
        | cons hd tl ih =>
          rcases List.nodup_cons.mp hnodup with ⟨hnot, hnd_tl⟩
          rcases List.mem_cons.mp hmL with hhd | htl
          · subst hhd
            simp only [List.map_cons, RatStarPoly.monomCoeff_cons, ↓reduceIte]
            suffices RatStarPoly.monomCoeff m
                (tl.map fun w : FreeMonoid (ℕ × Bool) ↦
                  (RatStarPoly.monomCoeff w.toList D_raw, w.toList)) = 0 by
              rw [this, add_zero]
            apply RatStarPoly.monomCoeff_eq_zero_of_not_mem
            rw [List.map_map]
            intro hmem
            rcases List.mem_map.mp hmem with ⟨w, hw, heq⟩
            dsimp only [Function.comp_def] at heq
            have hw_eq : w = FreeMonoid.ofList m := by
              rw [← heq, FreeMonoid.ofList_toList]
            exact hnot (hw_eq ▸ hw)
          · have hne : hd.toList ≠ m := fun h ↦
              hnot ((show FreeMonoid.ofList m = hd by rw [← h, FreeMonoid.ofList_toList]) ▸ htl)
            simp only [List.map_cons, RatStarPoly.monomCoeff_cons, ite_eq_right hne]
            exact ih hnd_tl htl
      exact hmem_eq T (Finset.nodup_toList _) hmT
    · have hnot_D : m ∉ D_raw.map Prod.snd := by
        intro hmD
        apply hmT
        rw [Finset.mem_toList, Finset.mem_union]
        rcases List.mem_map.mp hmD with ⟨t, ht, rfl⟩
        rcases RatStarPoly.mem_sub_iff.mp ht with hL | ⟨s, hs, rfl⟩
        · right
          exact List.mem_toFinset.mpr
            (List.mem_map_of_mem (f := fun x ↦ FreeMonoid.ofList x.2) hL)
        · left
          exact hR_supp s hs
      have h0_raw : RatStarPoly.monomCoeff m D_raw = 0 :=
        RatStarPoly.monomCoeff_eq_zero_of_not_mem hnot_D
      have h0_can : RatStarPoly.monomCoeff m D_canon = 0 := by
        apply RatStarPoly.monomCoeff_eq_zero_of_not_mem
        dsimp [D_canon]
        rw [List.map_map]
        intro hmem
        rcases List.mem_map.mp hmem with ⟨w, hw, heq⟩
        dsimp only [Function.comp_def] at heq
        have hw_eq : FreeMonoid.ofList m = w := by
          rw [← heq, FreeMonoid.ofList_toList]
        exact hmT (hw_eq ▸ hw)
      rw [h0_can, h0_raw]
  have hcoeff_le : ∀ m : FreeMonoid (ℕ × Bool),
      (|(RatStarPoly.monomCoeff m.toList D_raw).re| +
        |(RatStarPoly.monomCoeff m.toList D_raw).im| : ℝ) ≤
        2 * polyL1Norm (L_poly.toStarPolynomial - R.toStarPolynomial) := by
    intro m
    let z := RatStarPoly.monomCoeff m.toList D_raw
    have hz_eq : GaussianRat.toComplex z =
        (RatStarPoly.starPolyToMonoidAlg
          (L_poly.toStarPolynomial - R.toStarPolynomial)).coeff m := by
      rw [← RatStarPoly.toStarPolynomial_sub, ← FreeMonoid.ofList_toList m]
      exact (RatStarPoly.starPolyToMonoidAlg_apply D_raw m.toList).symm
    have hre_le : |(z.re : ℝ)| ≤ ‖GaussianRat.toComplex z‖ := by
      rw [← GaussianRat.toComplex_re z]; exact Complex.abs_re_le_norm _
    have him_le : |(z.im : ℝ)| ≤ ‖GaussianRat.toComplex z‖ := by
      rw [← GaussianRat.toComplex_im z]; exact Complex.abs_im_le_norm _
    have hsingle_le : ‖GaussianRat.toComplex z‖ ≤
        polyL1Norm (L_poly.toStarPolynomial - R.toStarPolynomial) := by
      rw [hz_eq]
      dsimp [polyL1Norm]
      by_cases hmem :
          m ∈ (RatStarPoly.starPolyToMonoidAlg
            (L_poly.toStarPolynomial - R.toStarPolynomial)).coeff.support
      · exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hmem
      · rw [Finsupp.notMem_support_iff.mp hmem, norm_zero]
        exact polyL1Norm_nonneg _
    have hcast_abs : (|z.re| + |z.im| : ℝ) = |(z.re : ℝ)| + |(z.im : ℝ)| := by
      simp [Rat.cast_abs]
    linarith
  have hbound_lt : (ratPolyOrderBound E D_canon : ℝ) < (δ_q : ℝ) := by
    have hle_sum_gen : ∀ L : List (FreeMonoid (ℕ × Bool)),
        (((L.map fun m ↦ (|((RatStarPoly.monomCoeff m.toList D_raw).re)| +
            |((RatStarPoly.monomCoeff m.toList D_raw).im)|) *
              (monomOrderBound E m.toList + 1)).sum : ℚ) : ℝ) ≤
          (2 * polyL1Norm (L_poly.toStarPolynomial - R.toStarPolynomial)) *
            (L.map fun m ↦ ((monomOrderBound E m.toList + 1 : ℚ) : ℝ)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [Rat.cast_add]
        conv_rhs => rw [mul_add]
        refine add_le_add ?_ ih
        rw [Rat.cast_mul]
        have h1 : (0 : ℝ) ≤ ((monomOrderBound E hd.toList + 1 : ℚ) : ℝ) := by
          have := one_le_monomOrderBound E hd.toList
          have hq : (0 : ℚ) ≤ monomOrderBound E hd.toList + 1 := by linarith
          exact_mod_cast hq
        have h2 : (((|(RatStarPoly.monomCoeff hd.toList D_raw).re| +
            |(RatStarPoly.monomCoeff hd.toList D_raw).im| : ℚ) : ℝ)) ≤
            2 * polyL1Norm (L_poly.toStarPolynomial - R.toStarPolynomial) := by
          simpa using hcoeff_le hd
        exact mul_le_mul_of_nonneg_right h2 h1
    have hle_sum : (ratPolyOrderBound E D_canon : ℝ) ≤
        (2 * polyL1Norm (L_poly.toStarPolynomial - R.toStarPolynomial)) *
          (T.map fun m ↦ ((monomOrderBound E m.toList + 1 : ℚ) : ℝ)).sum := by
      dsimp [ratPolyOrderBound, D_canon]
      rw [List.map_map]
      exact hle_sum_gen T
    calc
      (ratPolyOrderBound E D_canon : ℝ)
          ≤ (2 * polyL1Norm (L_poly.toStarPolynomial - R.toStarPolynomial)) * K_max :=
            hle_sum.trans (mul_le_mul_of_nonneg_left (by dsimp [K_max]; linarith)
              (by linarith [polyL1Norm_nonneg (L_poly.toStarPolynomial - R.toStarPolynomial)]))
      _ < (2 * ((δ_q : ℝ) / (4 * K_max))) * K_max :=
        mul_lt_mul_of_pos_right (by linarith) hK_pos
      _ = (δ_q : ℝ) / 2 := by field_simp; ring
      _ < (δ_q : ℝ) := by linarith
  have hbound_le_q : ratPolyOrderBound E D_canon ≤ δ_q :=
    (show ratPolyOrderBound E D_canon < δ_q by exact_mod_cast hbound_lt).le
  have hD_sa : IsSelfAdjoint D_canon.toStarPolynomial := by
    rw [hD_eq, RatStarPoly.toStarPolynomial_sub]
    exact (CReal_isSelfAdjoint hreal).sub (CReal_isSelfAdjoint (CReal_of_CRat hR_mem))
  have hsym_eq : (((2⁻¹ : ℝ) : ℂ) • (D_canon.toStarPolynomial + star D_canon.toStarPolynomial)) =
      D_canon.toStarPolynomial := by
    rw [hD_sa.star_eq]
    module
  have hD_in : ((ratPolyOrderBound E D_canon : ℝ) : ℂ) • (1 : TauCeti.StarPolynomial ℂ ℕ) +
      (L_poly.toStarPolynomial - R.toStarPolynomial) ∈ CRat E := by
    have := ratPolyOrderBound_add_sym_mem_CRat E D_canon
    rwa [hsym_eq, hD_eq, RatStarPoly.toStarPolynomial_sub] at this
  have hpad := rat_const_mem_CRat E (sub_nonneg.mpr hbound_le_q)
  have htot := add_mem_CRat (add_mem_CRat hpad hD_in) hR_mem
  convert htot using 1
  rw [hL_eq]
  push_cast
  module

end Papers.arxiv_2303_02301
