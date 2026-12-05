module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Overbeek, Jörg Endrullis, "A PBPO+
   Graph Rewriting Tutorial", arXiv:2301.12912, https://arxiv.org/abs/2301.12912, DOI:
   https://doi.org/10.4204/EPTCS.377.3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12912.Graphs
import Mathlib.Tactic.FinCases

/-!
# Worked Unlabeled Graph Rewriting Examples and Exercises (Sections 2–4)

This module formalizes the worked unlabeled directed multigraph examples and exercises from
Sections 2–4 of Overbeek and Endrullis, *"A PBPO+ Graph Rewriting Tutorial"* (`arXiv:2301.12912`),
simultaneously serving as concrete, non-degenerate joint witnesses for `ToyPO`, `ToyPB`,
pushout complements, `IsStrongMatch`, `PBPOStep`, and Proposition 4.1.

## Main definitions

* `ex1Rule`, `ex2G`, `ex2Match`, `ex2H`, `ex1H'`, `ex1H''`: Examples 1–3 and Exercise 1 (`ToyPO`).
* `ex4Rule`, `ex4G`, `ex4H`, `ex5Rule`, `ex5G`, `ex5H`: Examples 4–5 and Exercise 2 (`ToyPB`).
* `ex6tL`, `ex6m`, `ex6αStrong`, `ex6αWeak`: Example 6 (strong vs. non-strong matches).
* `ex7Rule`, `ex7GL`, `ex7GR`: Example 7 (`PBPO+` duplication, deletion, merging, addition, and
  edge redirection in `DirGraph`).

## Main results

* `example_2_matches`, `exercise_1_pushout`, `exercise_1_H'_fails`, `exercise_1_H''_fails`,
  `example_3_pushoutComplement`: complete verification of Examples 1–3 and Exercise 1.
* `example_4_toyPBStep`, `example_5_toyPBStep`, `exercise_2_empty_not_pullback`,
  `exercise_2_dup_not_pullback`: verification of Examples 4–5 and Exercise 2.
* `example_6_strong_vs_weak`: separation of strong matches from commutative squares.
* `example_7_pbpoStep`: Example 7 `PBPO+` step and joint non-vacuity witness for `proposition_4_1`.
-/

public section

namespace Papers.arxiv_2301_12912

open CategoryTheory CategoryTheory.Limits

private theorem isPushout_dirGraph_of_univ {S X Y Z : DirGraph.{0}}
    (f : S ⟶ X) (g : S ⟶ Y) (inl : X ⟶ Z) (inr : Y ⟶ Z)
    (hw : f ≫ inl = g ≫ inr)
    (hV : ∀ {W : Type} (a : X.V → W) (b : Y.V → W), (∀ s, a (f.toV s) = b (g.toV s)) →
      ∃! u : Z.V → W, (∀ x, u (inl.toV x) = a x) ∧ (∀ y, u (inr.toV y) = b y))
    (hE : ∀ {W : Type} (a : X.E → W) (b : Y.E → W), (∀ s, a (f.toE s) = b (g.toE s)) →
      ∃! u : Z.E → W, (∀ x, u (inl.toE x) = a x) ∧ (∀ y, u (inr.toE y) = b y)) :
    IsPushout f g inl inr := by
  rw [isPushout_iff_universal]
  refine ⟨hw, fun {H'} iX iY hcomm ↦ ?_⟩
  have hcommV : ∀ s, iX.toV (f.toV s) = iY.toV (g.toV s) :=
    fun s ↦ congrFun (congrArg DirGraph.Hom.toV hcomm) s
  have hcommE : ∀ s, iX.toE (f.toE s) = iY.toE (g.toE s) :=
    fun s ↦ congrFun (congrArg DirGraph.Hom.toE hcomm) s
  obtain ⟨uV, ⟨huVX, huVY⟩, huVuniq⟩ := hV iX.toV iY.toV hcommV
  obtain ⟨uE, ⟨huEX, huEY⟩, huEuniq⟩ := hE iX.toE iY.toE hcommE
  have hsrc : ∀ e : Z.E, uV (Z.src e) = H'.src (uE e) := by
    have h1 : (fun e ↦ uV (Z.src e)) = fun e ↦ H'.src (uE e) := by
      have ha : ∀ x : X.E, uV (Z.src (inl.toE x)) = H'.src (iX.toE x) := fun x ↦ by
        rw [← inl.map_src, huVX, iX.map_src]
      have hb : ∀ y : Y.E, uV (Z.src (inr.toE y)) = H'.src (iY.toE y) := fun y ↦ by
        rw [← inr.map_src, huVY, iY.map_src]
      have hc : ∀ s : S.E, H'.src (iX.toE (f.toE s)) = H'.src (iY.toE (g.toE s)) := fun s ↦ by
        rw [hcommE]
      obtain ⟨w, _, hwuniq⟩ := hE (fun x ↦ H'.src (iX.toE x)) (fun y ↦ H'.src (iY.toE y)) hc
      exact (hwuniq _ ⟨ha, hb⟩).trans (hwuniq _ ⟨fun x ↦ by rw [huEX], fun y ↦ by rw [huEY]⟩).symm
    exact congrFun h1
  have htgt : ∀ e : Z.E, uV (Z.tgt e) = H'.tgt (uE e) := by
    have h1 : (fun e ↦ uV (Z.tgt e)) = fun e ↦ H'.tgt (uE e) := by
      have ha : ∀ x : X.E, uV (Z.tgt (inl.toE x)) = H'.tgt (iX.toE x) := fun x ↦ by
        rw [← inl.map_tgt, huVX, iX.map_tgt]
      have hb : ∀ y : Y.E, uV (Z.tgt (inr.toE y)) = H'.tgt (iY.toE y) := fun y ↦ by
        rw [← inr.map_tgt, huVY, iY.map_tgt]
      have hc : ∀ s : S.E, H'.tgt (iX.toE (f.toE s)) = H'.tgt (iY.toE (g.toE s)) := fun s ↦ by
        rw [hcommE]
      obtain ⟨w, _, hwuniq⟩ := hE (fun x ↦ H'.tgt (iX.toE x)) (fun y ↦ H'.tgt (iY.toE y)) hc
      exact (hwuniq _ ⟨ha, hb⟩).trans (hwuniq _ ⟨fun x ↦ by rw [huEX], fun y ↦ by rw [huEY]⟩).symm
    exact congrFun h1
  refine ⟨⟨uV, uE, hsrc, htgt⟩, ⟨DirGraph.hom_ext huVX huEX, DirGraph.hom_ext huVY huEY⟩,
    fun y ⟨hyX, hyY⟩ ↦ ?_⟩
  have hyV := huVuniq y.toV
    ⟨fun x ↦ congrFun (congrArg DirGraph.Hom.toV hyX) x,
     fun x ↦ congrFun (congrArg DirGraph.Hom.toV hyY) x⟩
  have hyE := huEuniq y.toE
    ⟨fun x ↦ congrFun (congrArg DirGraph.Hom.toE hyX) x,
     fun x ↦ congrFun (congrArg DirGraph.Hom.toE hyY) x⟩
  exact DirGraph.Hom.ext hyV hyE

private theorem isPullback_dirGraph_of_elements {P X Y Z : DirGraph.{0}}
    (fst : P ⟶ X) (snd : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    (hw : fst ≫ f = snd ≫ g)
    (hVinj : ∀ p₁ p₂ : P.V, fst.toV p₁ = fst.toV p₂ → snd.toV p₁ = snd.toV p₂ → p₁ = p₂)
    (hVsurj : ∀ x : X.V, ∀ y : Y.V, f.toV x = g.toV y → ∃ p : P.V, fst.toV p = x ∧ snd.toV p = y)
    (hEinj : ∀ p₁ p₂ : P.E, fst.toE p₁ = fst.toE p₂ → snd.toE p₁ = snd.toE p₂ → p₁ = p₂)
    (hEsurj : ∀ x : X.E, ∀ y : Y.E, f.toE x = g.toE y →
      ∃ p : P.E, fst.toE p = x ∧ snd.toE p = y) :
    IsPullback fst snd f g := by
  rw [DirGraph.isPullback_iff]
  refine ⟨?_, ?_⟩
  · rw [Types.isPullback_iff]
    refine ⟨by ext p; exact congrFun (congrArg DirGraph.Hom.toV hw) p,
      fun p₁ p₂ ⟨h₁, h₂⟩ ↦ hVinj p₁ p₂ h₁ h₂, fun x y h ↦ hVsurj x y h⟩
  · rw [Types.isPullback_iff]
    refine ⟨by ext p; exact congrFun (congrArg DirGraph.Hom.toE hw) p,
      fun p₁ p₂ ⟨h₁, h₂⟩ ↦ hEinj p₁ p₂ h₁ h₂, fun x y h ↦ hEsurj x y h⟩

/-! ### Examples 1, 2, 3 and Exercise 1 (`ToyPO`) -/

section ToyPOExamples

/-- Example 1 left-hand side `L`: `a (0) → b (1)`. -/
abbrev ex1L : DirGraph.{0} where
  V := Fin 2
  E := Fin 1
  src _ := 0
  tgt _ := 1

/-- Example 1 right-hand side `R`: `ab (0)` with a loop, plus isolated vertex `c (1)`. -/
abbrev ex1R : DirGraph.{0} where
  V := Fin 2
  E := Fin 1
  src _ := 0
  tgt _ := 0

/-- Example 1 `ToyPO` rule `ρ : L ⟶ R` identifying `a` and `b` and adding `c`. -/
abbrev ex1Rule : ToyPORule DirGraph.{0} where
  lhs := ex1L
  rhs := ex1R
  hom := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Example 2 host graph `G`: `d (0) → a (1) → b (2)` and `e (3) ⇄ f (4)` with loop `f → f`. -/
abbrev ex2G : DirGraph.{0} where
  V := Fin 5
  E := Fin 5
  src e := match e.val with
    | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | _ => 4
  tgt e := match e.val with
    | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 3 | _ => 4

/-- Example 2 match `m : L ↣ G` sending `a ↦ 1, b ↦ 2` and the edge to `a → b`. -/
abbrev ex2Match : ToyPOMatch ex1Rule where
  host := ex2G
  hom :=
    ⟨fun v ↦ if v = 0 then 1 else 2,
     fun _ ↦ 1,
     fun e ↦ by fin_cases e; rfl,
     fun e ↦ by fin_cases e; rfl⟩
  mono := (DirGraph.mono_iff_injective _).mpr
    ⟨fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all,
     fun x y _ ↦ by fin_cases x; fin_cases y; rfl⟩

/-- Non-injective homomorphism `L ⟶ G` collapsing `a, b ↦ f` and mapping the edge to `f → f`. -/
@[expose]
def ex2NonMatch : ex1L ⟶ ex2G where
  toV _ := 4
  toE _ := 4
  map_src _ := rfl
  map_tgt _ := rfl

/-- Example 2: `ex2G` admits the other three injective matches (`d → a`, `e → f`, `f → e`), while
the homomorphism onto the loop `f → f` is not a match (not monic). -/
theorem example_2_matches :
    (∃ m₁ m₂ m₃ : ex1L ⟶ ex2G,
      Mono m₁ ∧ Mono m₂ ∧ Mono m₃ ∧
      m₁.toV 0 = 0 ∧ m₁.toV 1 = 1 ∧
      m₂.toV 0 = 3 ∧ m₂.toV 1 = 4 ∧
      m₃.toV 0 = 4 ∧ m₃.toV 1 = 3) ∧
    ¬ Mono ex2NonMatch := by
  refine ⟨?_, ?_⟩
  · let m₁ : ex1L ⟶ ex2G :=
      ⟨fun v ↦ if v = 0 then 0 else 1, fun _ ↦ 0,
       fun e ↦ by fin_cases e; rfl, fun e ↦ by fin_cases e; rfl⟩
    let m₂ : ex1L ⟶ ex2G :=
      ⟨fun v ↦ if v = 0 then 3 else 4, fun _ ↦ 2,
       fun e ↦ by fin_cases e; rfl, fun e ↦ by fin_cases e; rfl⟩
    let m₃ : ex1L ⟶ ex2G :=
      ⟨fun v ↦ if v = 0 then 4 else 3, fun _ ↦ 3,
       fun e ↦ by fin_cases e; rfl, fun e ↦ by fin_cases e; rfl⟩
    have hm₁ : Mono m₁ := (DirGraph.mono_iff_injective _).mpr
      ⟨fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all [m₁],
       fun x y _ ↦ by fin_cases x; fin_cases y; rfl⟩
    have hm₂ : Mono m₂ := (DirGraph.mono_iff_injective _).mpr
      ⟨fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all [m₂],
       fun x y _ ↦ by fin_cases x; fin_cases y; rfl⟩
    have hm₃ : Mono m₃ := (DirGraph.mono_iff_injective _).mpr
      ⟨fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all [m₃],
       fun x y _ ↦ by fin_cases x; fin_cases y; rfl⟩
    exact ⟨m₁, m₂, m₃, hm₁, hm₂, hm₃, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro hm
    have hinj := ((DirGraph.mono_iff_injective ex2NonMatch).mp hm).1
    have h01 : (0 : Fin 2) = 1 := hinj rfl
    exact absurd h01 (by decide)

/-- Example 2 / Exercise 1 pushout result `H`: `d (0) → ab (1) (loop)`, `c (2)`, `e (3) ⇄ f (4)`
with loop `f → f`. -/
abbrev ex2H : DirGraph.{0} where
  V := Fin 5
  E := Fin 5
  src e := match e.val with
    | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | _ => 4
  tgt e := match e.val with
    | 0 => 1 | 1 => 1 | 2 => 4 | 3 => 3 | _ => 4

/-- Coprojection `i_G : G ⟶ H` of Example 2 / Exercise 1. -/
@[expose]
def ex2iG : ex2G ⟶ ex2H where
  toV v := match v.val with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 3 | _ => 4
  toE := id
  map_src e := by fin_cases e <;> rfl
  map_tgt e := by fin_cases e <;> rfl

/-- Coprojection `i_R : R ⟶ H` of Example 2 / Exercise 1. -/
@[expose]
def ex2iR : ex1R ⟶ ex2H where
  toV v := if v = 0 then 1 else 2
  toE _ := 1
  map_src e := by fin_cases e; rfl
  map_tgt e := by fin_cases e; rfl

/-- Exercise 1 (parts 1 and 3) / Example 2: `(ex2iG, ex2iR)` is a pushout of `(ex2Match.hom,
ex1Rule.hom)`, inducing a `ToyPO` rewrite step `ex2G ⇒ ex2H`. -/
theorem exercise_1_pushout :
    IsPushout ex2Match.hom ex1Rule.hom ex2iG ex2iR ∧
    ToyPOStep ex1Rule ex2Match ex2H := by
  have hpo : IsPushout ex2Match.hom ex1Rule.hom ex2iG ex2iR := by
    refine isPushout_dirGraph_of_univ ex2Match.hom ex1Rule.hom ex2iG ex2iR ?_ ?_ ?_
    · ext x <;> (fin_cases x <;> rfl)
    · intro W a b hcomm
      have ha1 : a 1 = b 0 := hcomm 0
      have ha2 : a 2 = b 0 := hcomm 1
      let u : Fin 5 → W := fun v ↦ match v.val with
        | 0 => a 0 | 1 => b 0 | 2 => b 1 | 3 => a 3 | _ => a 4
      refine ⟨u, ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun u' ⟨h1, h2⟩ ↦ ?_⟩
      · fin_cases x
        · rfl
        · exact ha1.symm
        · exact ha2.symm
        · rfl
        · rfl
      · fin_cases y <;> rfl
      · funext v
        fin_cases v
        · exact h1 0
        · exact h2 0
        · exact h2 1
        · exact h1 3
        · exact h1 4
    · intro W a b hcomm
      have ha1 : a 1 = b 0 := hcomm 0
      refine ⟨a, ⟨fun _ ↦ rfl, fun y ↦ ?_⟩, fun u' ⟨h1, _⟩ ↦ funext h1⟩
      fin_cases y
      exact ha1
  exact ⟨hpo, (toyPOStep_iff ex1Rule ex2Match ex2H).mpr ⟨ex2iG, ex2iR, hpo⟩⟩

/-- Example 3: inverting the pushout square of Exercise 1 yields a pushout complement for
`ex1Rule.hom` and `ex2iR`. -/
theorem example_3_pushoutComplement :
    IsPushoutComplement ex1Rule.hom ex2iR ex2Match.hom ex2iG :=
  (isPushoutComplement_iff _ _ _ _).mpr exercise_1_pushout.1.flip

/-- Exercise 1 competing candidate `H'`: identifies `c, e, f` into one looped vertex `2`. -/
abbrev ex1H' : DirGraph.{0} where
  V := Fin 3
  E := Fin 3
  src e := match e.val with | 0 => 0 | 1 => 1 | _ => 2
  tgt e := match e.val with | 0 => 1 | 1 => 1 | _ => 2

/-- Candidate morphism `i_G' : G ⟶ H'` of Exercise 1. -/
@[expose]
def ex1iG' : ex2G ⟶ ex1H' where
  toV v := match v.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 2
  toE e := match e.val with | 0 => 0 | 1 => 1 | _ => 2
  map_src e := by fin_cases e <;> rfl
  map_tgt e := by fin_cases e <;> rfl

/-- Candidate morphism `i_R' : R ⟶ H'` of Exercise 1. -/
@[expose]
def ex1iR' : ex1R ⟶ ex1H' where
  toV v := if v = 0 then 1 else 2
  toE _ := 1
  map_src e := by fin_cases e; rfl
  map_tgt e := by fin_cases e; rfl

/-- Exercise 1 competing candidate `H''`: adds an extra isolated vertex `g (5)` to `H`. -/
abbrev ex1H'' : DirGraph.{0} where
  V := Fin 6
  E := Fin 5
  src e := match e.val with
    | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | _ => 4
  tgt e := match e.val with
    | 0 => 1 | 1 => 1 | 2 => 4 | 3 => 3 | _ => 4

/-- Candidate morphism `i_G'' : G ⟶ H''` of Exercise 1. -/
@[expose]
def ex1iG'' : ex2G ⟶ ex1H'' where
  toV v := match v.val with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 3 | _ => 4
  toE := id
  map_src e := by fin_cases e <;> rfl
  map_tgt e := by fin_cases e <;> rfl

/-- Candidate morphism `i_R'' : R ⟶ H''` of Exercise 1. -/
@[expose]
def ex1iR'' : ex1R ⟶ ex1H'' where
  toV v := if v = 0 then 1 else 2
  toE _ := 1
  map_src e := by fin_cases e; rfl
  map_tgt e := by fin_cases e; rfl

/-- Exercise 1 (parts 2 and 4a): `H'` is a valid candidate solution, yet no mediating morphism
`x : H' ⟶ H` exists (identification of `c` and `e` cannot be undone), so `H'` is not a pushout. -/
theorem exercise_1_H'_fails :
    ex2Match.hom ≫ ex1iG' = ex1Rule.hom ≫ ex1iR' ∧
    (¬ ∃ x : ex1H' ⟶ ex2H, ex1iG' ≫ x = ex2iG ∧ ex1iR' ≫ x = ex2iR) ∧
    ¬ IsPushout ex2Match.hom ex1Rule.hom ex1iG' ex1iR' := by
  have hcomm : ex2Match.hom ≫ ex1iG' = ex1Rule.hom ≫ ex1iR' := by
    ext x <;> (fin_cases x <;> rfl)
  have hno : ¬ ∃ x : ex1H' ⟶ ex2H, ex1iG' ≫ x = ex2iG ∧ ex1iR' ≫ x = ex2iR := by
    rintro ⟨x, hG, hR⟩
    have h1 : x.toV 2 = 3 := congrFun (congrArg DirGraph.Hom.toV hG) 3
    have h2 : x.toV 2 = 2 := congrFun (congrArg DirGraph.Hom.toV hR) 1
    exact absurd (h1.symm.trans h2) (by decide)
  refine ⟨hcomm, hno, fun hpo ↦ hno ?_⟩
  obtain ⟨_, huniv⟩ := (isPushout_iff_universal _ _ _ _).mp hpo
  obtain ⟨x, hx, _⟩ := huniv ex2iG ex2iR exercise_1_pushout.1.w
  exact ⟨x, hx⟩

/-- Exercise 1 (parts 2 and 4b): `H''` is a valid candidate solution, yet two distinct mediating
morphisms `x₁ ≠ x₂ : H'' ⟶ H` exist (the extra vertex `g` maps freely), so `H''` is not a
pushout. -/
theorem exercise_1_H''_fails :
    ex2Match.hom ≫ ex1iG'' = ex1Rule.hom ≫ ex1iR'' ∧
    (∃ x₁ x₂ : ex1H'' ⟶ ex2H, x₁ ≠ x₂ ∧
      (ex1iG'' ≫ x₁ = ex2iG ∧ ex1iR'' ≫ x₁ = ex2iR) ∧
      (ex1iG'' ≫ x₂ = ex2iG ∧ ex1iR'' ≫ x₂ = ex2iR)) ∧
    ¬ IsPushout ex2Match.hom ex1Rule.hom ex1iG'' ex1iR'' := by
  have hcomm : ex2Match.hom ≫ ex1iG'' = ex1Rule.hom ≫ ex1iR'' := by
    ext x <;> (fin_cases x <;> rfl)
  let x₁ : ex1H'' ⟶ ex2H :=
    ⟨fun v ↦ match v.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 0,
     id, fun e ↦ by fin_cases e <;> rfl, fun e ↦ by fin_cases e <;> rfl⟩
  let x₂ : ex1H'' ⟶ ex2H :=
    ⟨fun v ↦ match v.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 2,
     id, fun e ↦ by fin_cases e <;> rfl, fun e ↦ by fin_cases e <;> rfl⟩
  have hne : x₁ ≠ x₂ := fun h ↦
    absurd (congrFun (congrArg DirGraph.Hom.toV h) 5) (by decide)
  have hx₁ : ex1iG'' ≫ x₁ = ex2iG ∧ ex1iR'' ≫ x₁ = ex2iR :=
    ⟨by ext v <;> (fin_cases v <;> rfl), by ext v <;> (fin_cases v <;> rfl)⟩
  have hx₂ : ex1iG'' ≫ x₂ = ex2iG ∧ ex1iR'' ≫ x₂ = ex2iR :=
    ⟨by ext v <;> (fin_cases v <;> rfl), by ext v <;> (fin_cases v <;> rfl)⟩
  refine ⟨hcomm, ⟨x₁, x₂, hne, hx₁, hx₂⟩, fun hpo ↦ hne ?_⟩
  obtain ⟨_, huniv⟩ := (isPushout_iff_universal _ _ _ _).mp hpo
  obtain ⟨u, _, huniq⟩ := huniv ex2iG ex2iR exercise_1_pushout.1.w
  exact (huniq x₁ hx₁).trans (huniq x₂ hx₂).symm

end ToyPOExamples

/-! ### Examples 4, 5 and Exercise 2 (`ToyPB`) -/

section ToyPBExamples

/-- Example 4 left type graph `L'`: `a (0) ⇄ b (1)`. -/
abbrev ex4L' : DirGraph.{0} where
  V := Fin 2
  E := Fin 2
  src e := if e = 0 then 0 else 1
  tgt e := if e = 0 then 1 else 0

/-- Example 4 right type graph `R'`: two parallel edges `a (0) ⇉ b (1)`. -/
abbrev ex4R' : DirGraph.{0} where
  V := Fin 2
  E := Fin 2
  src _ := 0
  tgt _ := 1

/-- Example 4 `ToyPB` rule `ρ : R' ⟶ L'` duplicating `a`-originating edges and deleting
`b`-originating edges. -/
abbrev ex4Rule : ToyPBRule DirGraph.{0} where
  lhsType := ex4L'
  rhsType := ex4R'
  hom := ⟨id, fun _ ↦ 0, fun e ↦ by fin_cases e <;> rfl, fun e ↦ by fin_cases e <;> rfl⟩

/-- Example 4 bipartite host graph `G`: `a₁ (0) → b₁ (1) → a₂ (2)`. -/
abbrev ex4G : DirGraph.{0} where
  V := Fin 3
  E := Fin 2
  src e := if e = 0 then 0 else 1
  tgt e := if e = 0 then 1 else 2

/-- Example 4 adherence morphism `α : G ⟶ L'`. -/
@[expose]
def ex4α : ex4G ⟶ ex4L' where
  toV v := match v.val with | 0 => 0 | 1 => 1 | _ => 0
  toE := id
  map_src e := by fin_cases e <;> rfl
  map_tgt e := by fin_cases e <;> rfl

/-- Example 4 pullback result `H`: edge `a₁ → b₁` duplicated, edge `b₁ → a₂` deleted. -/
abbrev ex4H : DirGraph.{0} where
  V := Fin 3
  E := Fin 2
  src _ := 0
  tgt _ := 1

/-- Example 4: `(ex4G, ex4α)` rewrites in `ToyPB` to `ex4H`. -/
theorem example_4_toyPBStep : ToyPBStep ex4Rule ex4α ex4H := by
  let iG : ex4H ⟶ ex4G := ⟨id, fun _ ↦ 0, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let iR : ex4H ⟶ ex4R' :=
    ⟨fun v ↦ match v.val with | 0 => 0 | 1 => 1 | _ => 0,
     id, fun e ↦ by fin_cases e <;> rfl, fun e ↦ by fin_cases e <;> rfl⟩
  refine (toyPBStep_iff ex4Rule ex4α ex4H).mpr
    ⟨iG, iR, isPullback_dirGraph_of_elements iG iR ex4α ex4Rule.hom ?_ ?_ ?_ ?_ ?_⟩
  · ext x <;> (fin_cases x <;> rfl)
  · intro p₁ p₂ h₁ _; exact h₁
  · intro x y h
    refine ⟨x, rfl, ?_⟩
    fin_cases x <;> fin_cases y <;> simp_all [ex4α, iR]
  · intro p₁ p₂ _ h₂; exact h₂
  · intro x y h
    fin_cases x <;> fin_cases y
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

/-- Example 5 left type graph `L'`: single vertex `ab (0)` with a blue loop (`0`) and red loop
(`1`). -/
abbrev ex5L' : DirGraph.{0} where
  V := Fin 1
  E := Fin 2
  src _ := 0
  tgt _ := 0

/-- Example 5 right type graph `R'`: `a (0) → b (1)`. -/
abbrev ex5R' : DirGraph.{0} where
  V := Fin 2
  E := Fin 1
  src _ := 0
  tgt _ := 1

/-- Example 5 `ToyPB` rule `τ : R' ⟶ L'` deleting red edges and splitting vertices so blue edges
become one-way bipartite edges. -/
abbrev ex5Rule : ToyPBRule DirGraph.{0} where
  lhsType := ex5L'
  rhsType := ex5R'
  hom := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Example 5 host graph `G`: two vertices with a blue edge `0 → 1` and a red edge `1 → 0`. -/
abbrev ex5G : DirGraph.{0} where
  V := Fin 2
  E := Fin 2
  src e := if e = 0 then 0 else 1
  tgt e := if e = 0 then 1 else 0

/-- Example 5 adherence morphism `α : G ⟶ L'`. -/
@[expose]
def ex5α : ex5G ⟶ ex5L' where
  toV _ := 0
  toE := id
  map_src _ := rfl
  map_tgt _ := rfl

/-- Example 5 pullback result `H`: four split vertices `Fin 2 × Fin 2` and a single blue edge
`(0, a) → (1, b)`. -/
abbrev ex5H : DirGraph.{0} where
  V := Fin 2 × Fin 2
  E := Fin 1
  src _ := (0, 0)
  tgt _ := (1, 1)

/-- Example 5: `(ex5G, ex5α)` rewrites in `ToyPB` to `ex5H`. -/
theorem example_5_toyPBStep : ToyPBStep ex5Rule ex5α ex5H := by
  let iG : ex5H ⟶ ex5G := ⟨Prod.fst, fun _ ↦ 0, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let iR : ex5H ⟶ ex5R' := ⟨Prod.snd, fun _ ↦ 0, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine (toyPBStep_iff ex5Rule ex5α ex5H).mpr
    ⟨iG, iR, isPullback_dirGraph_of_elements iG iR ex5α ex5Rule.hom ?_ ?_ ?_ ?_ ?_⟩
  · ext x <;> rfl
  · intro p₁ p₂ h₁ h₂; exact Prod.ext h₁ h₂
  · intro x y _; exact ⟨(x, y), rfl, rfl⟩
  · intro p₁ p₂ _ _; fin_cases p₁; fin_cases p₂; rfl
  · intro x y h
    fin_cases x <;> fin_cases y
    · exact ⟨0, rfl, rfl⟩
    · exact absurd h (by decide)

/-- Exercise 2 (existence failure): the empty graph forms a commuting competing span for Example 4,
yet fails pullback universality because no morphism `ex4H ⟶ DirGraph.empty` exists. -/
theorem exercise_2_empty_not_pullback :
    DirGraph.fromEmpty ex4G ≫ ex4α = DirGraph.fromEmpty ex4R' ≫ ex4Rule.hom ∧
    ¬ IsPullback (DirGraph.fromEmpty ex4G) (DirGraph.fromEmpty ex4R') ex4α ex4Rule.hom := by
  refine ⟨by ext x <;> exact PEmpty.elim x, fun hpb ↦ ?_⟩
  obtain ⟨iG, iR, hpbH⟩ := (toyPBStep_iff ex4Rule ex4α ex4H).mp example_4_toyPBStep
  have x := hpb.lift iG iR hpbH.w
  exact PEmpty.elim (x.toV 0)

/-- Exercise 2 (uniqueness failure): duplicating `ex4H` gives a competing span with two distinct
mediating morphisms from `ex4H`, hence failing pullback universality. -/
theorem exercise_2_dup_not_pullback :
    ∃ (H₂ : DirGraph.{0}) (jG : H₂ ⟶ ex4G) (jR : H₂ ⟶ ex4R'),
      jG ≫ ex4α = jR ≫ ex4Rule.hom ∧
      (∃ x₁ x₂ : ex4H ⟶ H₂, x₁ ≠ x₂ ∧
        (∃ (iG : ex4H ⟶ ex4G) (iR : ex4H ⟶ ex4R'),
          iG ≫ ex4α = iR ≫ ex4Rule.hom ∧
          x₁ ≫ jG = iG ∧ x₁ ≫ jR = iR ∧ x₂ ≫ jG = iG ∧ x₂ ≫ jR = iR)) ∧
      ¬ IsPullback jG jR ex4α ex4Rule.hom := by
  let H₂ : DirGraph.{0} :=
    { V := Bool × Fin 3
      E := Bool × Fin 2
      src e := (e.1, 0)
      tgt e := (e.1, 1) }
  let jG : H₂ ⟶ ex4G := ⟨Prod.snd, fun _ ↦ 0, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let jR : H₂ ⟶ ex4R' :=
    ⟨fun v ↦ match v.2.val with | 0 => 0 | 1 => 1 | _ => 0,
     Prod.snd, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcomm : jG ≫ ex4α = jR ≫ ex4Rule.hom := by
    ext x
    · rcases x with ⟨b, v⟩; fin_cases v <;> rfl
    · rfl
  let x₁ : ex4H ⟶ H₂ := ⟨fun v ↦ (false, v), fun e ↦ (false, e), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let x₂ : ex4H ⟶ H₂ := ⟨fun v ↦ (true, v), fun e ↦ (true, e), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hne : x₁ ≠ x₂ := fun h ↦
    absurd (congrArg Prod.fst (congrFun (congrArg DirGraph.Hom.toV h) 0)) (by decide)
  let iG : ex4H ⟶ ex4G := ⟨id, fun _ ↦ 0, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let iR : ex4H ⟶ ex4R' :=
    ⟨fun v ↦ match v.val with | 0 => 0 | 1 => 1 | _ => 0, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcommH : iG ≫ ex4α = iR ≫ ex4Rule.hom := by
    ext x <;> (fin_cases x <;> rfl)
  have hx₁G : x₁ ≫ jG = iG := by ext x <;> rfl
  have hx₁R : x₁ ≫ jR = iR := by ext x <;> rfl
  have hx₂G : x₂ ≫ jG = iG := by ext x <;> rfl
  have hx₂R : x₂ ≫ jR = iR := by ext x <;> rfl
  refine ⟨H₂, jG, jR, hcomm, ⟨x₁, x₂, hne, iG, iR, hcommH, hx₁G, hx₁R, hx₂G, hx₂R⟩, fun hpb ↦ ?_⟩
  exact hne (hpb.hom_ext (hx₁G.trans hx₂G.symm) (hx₁R.trans hx₂R.symm))

end ToyPBExamples

/-! ### Example 6 (Strong Match vs. Non-Strong Commutative Square) -/

section Example6

/-- Context type `L'` for Example 6: pattern `0 → 1`, context node `2` with loop `2 → 2`, and
context edge `2 → 1`. -/
abbrev ex6L' : DirGraph.{0} where
  V := Fin 3
  E := Fin 3
  src e := match e.val with | 0 => 0 | 1 => 2 | _ => 2
  tgt e := match e.val with | 0 => 1 | 1 => 1 | _ => 2

/-- Context typing `t_L : ex1L ↣ ex6L'`. -/
@[expose]
def ex6tL : ex1L ⟶ ex6L' where
  toV v := if v = 0 then 0 else 1
  toE _ := 0
  map_src e := by fin_cases e; rfl
  map_tgt e := by fin_cases e; rfl

/-- Host graph `G` for Example 6: two edges `0 → 1` and `2 → 1`. -/
abbrev ex6G : DirGraph.{0} where
  V := Fin 3
  E := Fin 2
  src e := if e = 0 then 0 else 2
  tgt _ := 1

/-- Match morphism `m : ex1L ↣ ex6G` selecting `0 → 1`. -/
@[expose]
def ex6m : ex1L ⟶ ex6G where
  toV v := if v = 0 then 0 else 1
  toE _ := 0
  map_src e := by fin_cases e; rfl
  map_tgt e := by fin_cases e; rfl

/-- Strong adherence `α₁ : ex6G ⟶ ex6L'` mapping context node `2` to `2` outside `t_L(L)`. -/
@[expose]
def ex6αStrong : ex6G ⟶ ex6L' where
  toV := id
  toE e := if e = 0 then 0 else 1
  map_src e := by fin_cases e <;> rfl
  map_tgt e := by fin_cases e <;> rfl

/-- Weak adherence `α₂ : ex6G ⟶ ex6L'` collapsing all of `ex6G` onto `t_L(L)`. -/
@[expose]
def ex6αWeak : ex6G ⟶ ex6L' where
  toV v := if v = 1 then 1 else 0
  toE _ := 0
  map_src e := by fin_cases e <;> rfl
  map_tgt e := by fin_cases e <;> rfl

/-- Example 6: `ex6αStrong` establishes a strong match for `ex6tL`, whereas `ex6αWeak` makes the
square commute (`ex6m ≫ ex6αWeak = ex6tL`) without being a strong match. -/
theorem example_6_strong_vs_weak :
    Mono ex6tL ∧
    IsStrongMatch ex6tL ex6m ex6αStrong ∧
    ex6m ≫ ex6αWeak = ex6tL ∧
    ¬ IsStrongMatch ex6tL ex6m ex6αWeak := by
  have hmono : Mono ex6tL := (DirGraph.mono_iff_injective ex6tL).mpr
    ⟨fun x y h ↦ by fin_cases x <;> fin_cases y <;> simp_all [ex6tL],
     fun x y _ ↦ by fin_cases x; fin_cases y; rfl⟩
  have hstrong : IsStrongMatch ex6tL ex6m ex6αStrong := by
    refine (isStrongMatch_iff ex6tL ex6m ex6αStrong).mpr
      (isPullback_dirGraph_of_elements (𝟙 ex1L) ex6m ex6tL ex6αStrong ?_ ?_ ?_ ?_ ?_)
    · ext x <;> (fin_cases x <;> rfl)
    · intro p₁ p₂ h₁ _; exact h₁
    · intro x y h
      fin_cases x <;> fin_cases y <;> simp_all [ex6tL, ex6αStrong, ex6m]
    · intro p₁ p₂ h₁ _; exact h₁
    · intro x y h
      fin_cases x; fin_cases y <;> simp_all [ex6tL, ex6αStrong, ex6m]
  have hcomm : ex6m ≫ ex6αWeak = ex6tL := by
    ext x <;> (fin_cases x <;> rfl)
  have hnot : ¬ IsStrongMatch ex6tL ex6m ex6αWeak := by
    intro hsm
    have hV := ((DirGraph.isPullback_iff _ _ _ _).mp
      ((isStrongMatch_iff ex6tL ex6m ex6αWeak).mp hsm)).1
    obtain ⟨_, _, hsurj⟩ := (Types.isPullback_iff _ _ _ _).mp hV
    obtain ⟨p, hp1, hp2⟩ := hsurj (0 : Fin 2) (2 : Fin 3) rfl
    have hp0 : p = 0 := hp1
    subst hp0
    exact absurd hp2 (by decide)
  exact ⟨hmono, hstrong, hcomm, hnot⟩

end Example6

/-! ### Example 7 (`PBPO+` Rewrite Step & Joint Non-Vacuity Witness for Proposition 4.1) -/

section Example7

/-- Example 7 pattern `L`: nodes `x (0), y (1), z (2)` with pattern edges `x → z` and `y → z`. -/
abbrev ex7L : DirGraph.{0} where
  V := Fin 3
  E := Fin 2
  src e := if e = 0 then 0 else 1
  tgt _ := 2

/-- Example 7 context type `L'`: nodes `x (0), y (1), z (2), c (3)` with pattern edges (`0, 1`),
context edges `x → c` (`2`, red), `c → z` (`3`, deleted), `y → x` (`4`), `y → z` (`5`, green),
and context loop `c → c` (`6`). -/
abbrev ex7L' : DirGraph.{0} where
  V := Fin 4
  E := Fin 7
  src e := match e.val with
    | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 3 | 4 => 1 | 5 => 1 | _ => 3
  tgt e := match e.val with
    | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 2 | _ => 3

/-- Example 7 interface `K`: duplicated nodes `x₁ (0), x₂ (1), y₁ (2), y₂ (3)` and `z (4)`, no
edges (both pattern edges deleted). -/
abbrev ex7K : DirGraph.{0} where
  V := Fin 5
  E := PEmpty
  src := PEmpty.elim
  tgt := PEmpty.elim

/-- Example 7 interface type `K'`: `K` plus context node `c (5)`, with duplicated red edges
`x₁ → c` (`0`), `x₂ → c` (`1`), edge `y₁ → x₁` (`2`), green edge `y₂ → z` (`3`), and context
loop `c → c` (`4`). -/
abbrev ex7K' : DirGraph.{0} where
  V := Fin 6
  E := Fin 5
  src e := match e.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 5
  tgt e := match e.val with | 0 => 5 | 1 => 5 | 2 => 0 | 3 => 4 | _ => 5

/-- Example 7 right-hand side `R`: merged nodes `x₁z (0)`, `x₂y₂ (1)`, kept `y₁ (2)`, fresh node
`u (3)`, and fresh loop `x₂y₂ → x₂y₂`. -/
abbrev ex7R : DirGraph.{0} where
  V := Fin 4
  E := Fin 1
  src _ := 1
  tgt _ := 1

/-- Example 7 interface-to-LHS morphism `l : K ⟶ L`. -/
abbrev ex7l : ex7K ⟶ ex7L where
  toV v := match v.val with | 0 | 1 => 0 | 2 | 3 => 1 | _ => 2
  toE := PEmpty.elim
  map_src e := PEmpty.elim e
  map_tgt e := PEmpty.elim e

/-- Example 7 interface-to-RHS morphism `r : K ⟶ R`. -/
abbrev ex7r : ex7K ⟶ ex7R where
  toV v := match v.val with | 0 | 4 => 0 | 1 | 3 => 1 | _ => 2
  toE := PEmpty.elim
  map_src e := PEmpty.elim e
  map_tgt e := PEmpty.elim e

/-- Example 7 context typing `t_L : L ↣ L'`. -/
abbrev ex7tL : ex7L ⟶ ex7L' where
  toV v := ⟨v.val, by omega⟩
  toE e := ⟨e.val, by omega⟩
  map_src e := by fin_cases e <;> rfl
  map_tgt e := by fin_cases e <;> rfl

/-- Example 7 interface typing `t_K : K ↣ K'`. -/
abbrev ex7tK : ex7K ⟶ ex7K' where
  toV v := ⟨v.val, by omega⟩
  toE := PEmpty.elim
  map_src e := PEmpty.elim e
  map_tgt e := PEmpty.elim e

/-- Example 7 type-level duplication/deletion morphism `l' : K' ⟶ L'`. -/
abbrev ex7l' : ex7K' ⟶ ex7L' where
  toV v := match v.val with | 0 | 1 => 0 | 2 | 3 => 1 | 4 => 2 | _ => 3
  toE e := match e.val with | 0 | 1 => 2 | 2 => 4 | 3 => 5 | _ => 6
  map_src e := by fin_cases e <;> rfl
  map_tgt e := by fin_cases e <;> rfl

/-- Example 7 `PBPO+` rule combining application conditions, duplication, deletion, merging,
fresh element addition, and edge redirection (Figure 5). -/
@[expose]
def ex7Rule : PBPORule DirGraph.{0} where
  L := ex7L
  L' := ex7L'
  K := ex7K
  K' := ex7K'
  R := ex7R
  l := ex7l
  r := ex7r
  tL := ex7tL
  tK := ex7tK
  l' := ex7l'
  isPullback := by
    refine isPullback_dirGraph_of_elements ex7l ex7tK ex7tL ex7l' ?_ ?_ ?_ ?_ ?_
    · ext x
      · fin_cases x <;> rfl
      · exact PEmpty.elim x
    · intro p₁ p₂ _ h₂
      have hv : p₁.val = p₂.val := congrArg (fun x : Fin 6 ↦ x.val) h₂
      exact Fin.ext hv
    · intro x y h
      fin_cases x <;> fin_cases y <;> first | exact absurd h (by decide) |
        (first | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩ | exact ⟨2, rfl, rfl⟩ |
          exact ⟨3, rfl, rfl⟩ | exact ⟨4, rfl, rfl⟩)
    · intro p₁; exact PEmpty.elim p₁
    · intro x y h
      fin_cases x <;> fin_cases y <;> exact absurd h (by decide)

/-- Example 7 host graph `G_L`: pattern `x (0), y (1), z (2)` plus two context nodes `c₁ (3),
c₂ (4)` connected by `c₁ → c₂`, with all permitted context edges present. -/
abbrev ex7GL : DirGraph.{0} where
  V := Fin 5
  E := Fin 7
  src e := match e.val with
    | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 4 | 4 => 1 | 5 => 1 | _ => 3
  tgt e := match e.val with
    | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 2 | 4 => 0 | 5 => 2 | _ => 4

/-- Example 7 intermediate graph `G_K`: duplicated `x₁ (0), x₂ (1), y₁ (2), y₂ (3)`, `z (4)`,
and preserved context `c₁ (5), c₂ (6)` with 5 surviving/duplicated edges. -/
abbrev ex7GK : DirGraph.{0} where
  V := Fin 7
  E := Fin 5
  src e := match e.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 5
  tgt e := match e.val with | 0 => 5 | 1 => 5 | 2 => 0 | 3 => 4 | _ => 6

/-- Example 7 result graph `G_R`: merged `x₁z (0), x₂y₂ (1)`, kept `y₁ (2)`, fresh `u (3)`,
context `c₁ (4), c₂ (5)`, duplicated red edges, redirected green edge `x₂y₂ → x₁z`, preserved
`c₁ → c₂`, and fresh loop `x₂y₂ → x₂y₂`. -/
abbrev ex7GR : DirGraph.{0} where
  V := Fin 6
  E := Fin 6
  src e := match e.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 4 | _ => 1
  tgt e := match e.val with | 0 => 4 | 1 => 4 | 2 => 0 | 3 => 0 | 4 => 5 | _ => 1

private abbrev ex7m : ex7L ⟶ ex7GL :=
  ⟨fun v ↦ ⟨v.val, by omega⟩, fun e ↦ ⟨e.val, by omega⟩,
   fun e ↦ by fin_cases e <;> rfl, fun e ↦ by fin_cases e <;> rfl⟩

private abbrev ex7α : ex7GL ⟶ ex7L' :=
  ⟨fun v ↦ match v.val with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 3,
   id, fun e ↦ by fin_cases e <;> rfl, fun e ↦ by fin_cases e <;> rfl⟩

private abbrev ex7gL : ex7GK ⟶ ex7GL :=
  ⟨fun v ↦ match v.val with | 0 | 1 => 0 | 2 | 3 => 1 | 4 => 2 | 5 => 3 | _ => 4,
   fun e ↦ match e.val with | 0 | 1 => 2 | 2 => 4 | 3 => 5 | _ => 6,
   fun e ↦ by fin_cases e <;> rfl, fun e ↦ by fin_cases e <;> rfl⟩

private abbrev ex7u' : ex7GK ⟶ ex7K' :=
  ⟨fun v ↦ match v.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5,
   id, fun e ↦ by fin_cases e <;> rfl, fun e ↦ by fin_cases e <;> rfl⟩

private abbrev ex7u : ex7K ⟶ ex7GK :=
  ⟨fun v ↦ ⟨v.val, by omega⟩, PEmpty.elim, fun e ↦ PEmpty.elim e, fun e ↦ PEmpty.elim e⟩

private abbrev ex7gR : ex7GK ⟶ ex7GR :=
  ⟨fun v ↦ match v.val with | 0 | 4 => 0 | 1 | 3 => 1 | 2 => 2 | 5 => 4 | _ => 5,
   fun e ↦ ⟨e.val, by omega⟩,
   fun e ↦ by fin_cases e <;> rfl, fun e ↦ by fin_cases e <;> rfl⟩

private abbrev ex7w : ex7R ⟶ ex7GR :=
  ⟨fun v ↦ ⟨v.val, by omega⟩, fun _ ↦ 5,
   fun e ↦ by fin_cases e; rfl, fun e ↦ by fin_cases e; rfl⟩

private theorem ex7_hsm : IsStrongMatch ex7tL ex7m ex7α := by
  refine (isStrongMatch_iff ex7tL ex7m ex7α).mpr
    (isPullback_dirGraph_of_elements (𝟙 ex7L) ex7m ex7tL ex7α ?_ ?_ ?_ ?_ ?_)
  · ext x <;> (fin_cases x <;> rfl)
  · intro p₁ p₂ h₁ _; exact h₁
  · intro x y h
    fin_cases x <;> fin_cases y <;> first | exact absurd h (by decide) |
      (first | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩ | exact ⟨2, rfl, rfl⟩)
  · intro p₁ p₂ h₁ _; exact h₁
  · intro x y h
    fin_cases x <;> fin_cases y <;> first | exact absurd h (by decide) |
      (first | exact ⟨0, rfl, rfl⟩ | exact ⟨1, rfl, rfl⟩)

private theorem ex7_hpb : IsPullback ex7gL ex7u' ex7α ex7l' := by
  refine isPullback_dirGraph_of_elements ex7gL ex7u' ex7α ex7l' ?_ ?_ ?_ ?_ ?_
  · ext x <;> (fin_cases x <;> rfl)
  · intro p₁ p₂ h₁ h₂
    apply Fin.ext
    have hv1 : (ex7gL.toV p₁).val = (ex7gL.toV p₂).val := congrArg Fin.val h₁
    have hv2 : (ex7u'.toV p₁).val = (ex7u'.toV p₂).val := congrArg Fin.val h₂
    rcases p₁ with ⟨i, hi⟩
    rcases p₂ with ⟨j, hj⟩
    change (match i with | 0 | 1 => (0 : Fin 5) | 2 | 3 => 1 | 4 => 2 | 5 => 3 | _ => 4).val =
        (match j with | 0 | 1 => (0 : Fin 5) | 2 | 3 => 1 | 4 => 2 | 5 => 3 | _ => 4).val at hv1
    change (match i with | 0 => (0 : Fin 6) | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5).val =
        (match j with | 0 => (0 : Fin 6) | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | _ => 5).val at hv2
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => rfl
    | 5, 6 | 6, 5 => simp at hv1
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
    | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
    | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6
    | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4
    | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 => simp at hv2
    | _ + 7, _ | _, _ + 7 => omega
  · intro x y h
    have hv : (ex7α.toV x).val = (ex7l'.toV y).val := congrArg Fin.val h
    rcases x with ⟨i, hi⟩
    rcases y with ⟨j, hj⟩
    change (match i with | 0 => (0 : Fin 4) | 1 => 1 | 2 => 2 | _ => 3).val =
      (match j with | 0 | 1 => (0 : Fin 4) | 2 | 3 => 1 | 4 => 2 | _ => 3).val at hv
    match i, j with
    | 0, 0 => exact ⟨0, rfl, rfl⟩
    | 0, 1 => exact ⟨1, rfl, rfl⟩
    | 1, 2 => exact ⟨2, rfl, rfl⟩
    | 1, 3 => exact ⟨3, rfl, rfl⟩
    | 2, 4 => exact ⟨4, rfl, rfl⟩
    | 3, 5 => exact ⟨5, rfl, rfl⟩
    | 4, 5 => exact ⟨6, rfl, rfl⟩
    | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 1, 0 | 1, 1 | 1, 4 | 1, 5
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 5 | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => simp at hv
    | _ + 5, _ | _, _ + 6 => omega
  · intro p₁ p₂ _ h₂; exact h₂
  · intro x y h
    exact ⟨y, h.symm, rfl⟩

private theorem ex7_hpo : IsPushout ex7u ex7r ex7gR ex7w := by
  refine isPushout_dirGraph_of_univ ex7u ex7r ex7gR ex7w ?_ ?_ ?_
  · ext x
    · fin_cases x <;> rfl
    · exact PEmpty.elim x
  · intro W a b hcomm
    let f : Fin 6 → W := fun v ↦ match v.val with
      | 0 => b 0 | 1 => b 1 | 2 => b 2 | 3 => b 3 | 4 => a 5 | _ => a 6
    refine ⟨f, ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun f' ⟨h1, h2⟩ ↦ ?_⟩
    · fin_cases x
      · exact (hcomm 0).symm
      · exact (hcomm 1).symm
      · exact (hcomm 2).symm
      · exact (hcomm 3).symm
      · exact (hcomm 4).symm
      · rfl
      · rfl
    · fin_cases y <;> rfl
    · funext v
      fin_cases v
      · exact h2 0
      · exact h2 1
      · exact h2 2
      · exact h2 3
      · exact h1 5
      · exact h1 6
  · intro W a b _
    let f : Fin 6 → W := fun e ↦ if h : e.val < 5 then a ⟨e.val, h⟩ else b 0
    refine ⟨f, ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun f' ⟨h1, h2⟩ ↦ ?_⟩
    · fin_cases x <;> rfl
    · fin_cases y; rfl
    · funext e
      fin_cases e
      · exact h1 0
      · exact h1 1
      · exact h1 2
      · exact h1 3
      · exact h1 4
      · exact h2 0

/-- Example 7 & Joint Non-Vacuity Witness for Proposition 4.1: `ex7Rule` has monic `t_L` and
induces a concrete `PBPO+` rewrite step `ex7GL ⇒ ex7GR` whose connecting morphism `u : K ⟶ G_K`
is monic by `proposition_4_1`. -/
theorem example_7_pbpoStep :
    Mono ex7Rule.tL ∧
    ∃ (m : ex7Rule.L ⟶ ex7GL) (α : ex7GL ⟶ ex7Rule.L')
      (gL : ex7GK ⟶ ex7GL) (u' : ex7GK ⟶ ex7Rule.K') (u : ex7Rule.K ⟶ ex7GK)
      (gR : ex7GK ⟶ ex7GR) (w : ex7Rule.R ⟶ ex7GR),
      IsStrongMatch ex7Rule.tL m α ∧
      IsPullback gL u' α ex7Rule.l' ∧
      u ≫ u' = ex7Rule.tK ∧
      Mono u ∧
      IsPushout u ex7Rule.r gR w ∧
      PBPOStep ex7Rule m α ex7GR := by
  have htL : Mono ex7Rule.tL := (DirGraph.mono_iff_injective ex7tL).mpr
    ⟨fun x y h ↦ Fin.ext (congrArg (fun v : Fin 4 ↦ v.val) h),
     fun x y h ↦ Fin.ext (congrArg (fun e : Fin 7 ↦ e.val) h)⟩
  have hu : ex7u ≫ ex7u' = ex7tK := by
    ext x
    · fin_cases x <;> rfl
    · exact PEmpty.elim x
  have hmono_u : Mono ex7u := proposition_4_1 (ρ := ex7Rule) ex7_hsm ex7_hpb hu (Or.inl htL)
  exact ⟨htL, ex7m, ex7α, ex7gL, ex7u', ex7u, ex7gR, ex7w, ex7_hsm, ex7_hpb, hu, hmono_u, ex7_hpo,
    (pbpoStep_iff ex7Rule ex7m ex7α ex7GR).mpr
      ⟨ex7_hsm, ex7GK, ex7gL, ex7u', ex7u, ex7gR, ex7w, ex7_hpb, hu, ex7_hpo⟩⟩

end Example7

end Papers.arxiv_2301_12912
