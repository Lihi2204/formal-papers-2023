module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Brinke, Erich Grädel, Lovro
   Mrkonjić, "Ehrenfeucht-Fra\"iss\'e Games in Semiring Semantics", arXiv:2308.04910 (v1),
   https://arxiv.org/abs/2308.04910v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.BackAndForth.EhrenfeuchtFraisse
public import Papers.arxiv_2308_04910.OneSidedGame
public import Papers.arxiv_2308_04910.ProvenanceSemirings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical Ehrenfeucht–Fraïssé, `thm-complIdem`, and `PosBool[X]`/`𝕎[X]` Incompleteness

Formalization of:
- Classical Ehrenfeucht–Fraïssé theorem and soundness/completeness of `G_m` and `G` on
  model-defining `BoolSemiring`-interpretations (`BrinkeGraedelMrkonjic.tex` L304–323);
- Section 3.1 `𝕎[x, y]` cardinality-threshold example (`L807–833`);
- Section 3.2 `FreeIdem2`, `π_A^{s,t} ≡ π_B^{s,t}`, and `thm-complIdem` (`L894–937`);
- Finite and infinitary completeness failures of `G_m`, `CG_m^n`, `BG_m`, and `G` on
  `PosBool[X]` and `𝕎[X]` (Figure 1).

Note: `prop-V1equiv` and the remaining Figure 1 counterexamples live in
`CompletenessCounterexamples.lean`. All results here are proved under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2308_04910
open FirstOrder
universe u v w w' s t

/-! ### Private monadic/pairUnary helpers and universe-lifting utilities -/

section SharedHelpers

private lemma instLiteral_map_unary_snoc {L : Language.{u, v}} {B : Type w'}
    (r : L.Relations 1) (p : Bool) (args : Fin 1 → Fin 1) (x : B) :
    (⟨1, r, p, args⟩ : InstLiteral L (Fin 1)).map (Fin.snoc (α := fun _ ↦ B) Fin.elim0 x) =
      ⟨1, r, p, fun _ ↦ x⟩ := by
  have h : Fin.snoc (α := fun _ ↦ B) Fin.elim0 x ∘ args = fun _ ↦ x := by
    funext i
    rw [Function.comp_apply, Fin.eq_zero (args i), show (0 : Fin 1) = Fin.last 0 from rfl,
      Fin.snoc_last]
  change (⟨1, r, p, Fin.snoc (α := fun _ ↦ B) Fin.elim0 x ∘ args⟩ : InstLiteral L B) = _
  rw [h]

private lemma equiv_comp_snoc {X : Type w'} {Y : Type w} (e : X ≃ Y) {n : ℕ}
    (f : Fin n → X) (z : X) : (⇑e ∘ Fin.snoc f z) = Fin.snoc (⇑e ∘ f) (e z) :=
  funext (Fin.lastCases (by simp) (fun _ ↦ by simp))

private noncomputable def monPosInterp {A : Type w} {S : Type s} [Zero S] (rVal : A → S) :
    Interp monadicLang A S where
  val l := match l.arity, l.rel, l.args with
    | 1, (), args => if l.pos then rVal (args 0) else 0

@[simp] private lemma monPosInterp_true {A : Type w} {S : Type s} [Zero S] (rVal : A → S)
    (args : Fin 1 → A) : monPosInterp rVal ⟨1, (), true, args⟩ = rVal (args 0) := rfl

@[simp] private lemma monPosInterp_false {A : Type w} {S : Type s} [Zero S] (rVal : A → S)
    (args : Fin 1 → A) : monPosInterp rVal ⟨1, (), false, args⟩ = 0 := rfl

private lemma monPosInterp_isModelDefining {A : Type w} {S : Type s} [Zero S] {rVal : A → S}
    (h : ∀ x : A, rVal x ≠ 0) : (monPosInterp rVal).IsModelDefining := by
  refine Interp.isModelDefining_iff.mpr fun ⟨arity, rel, pos, args⟩ ↦ ?_
  match arity, rel with
  | 1, () =>
    have hn : (⟨1, (), pos, args⟩ : InstLiteral monadicLang A).neg = ⟨1, (), !pos, args⟩ := rfl
    rw [hn]; cases pos <;> simp [h (args 0)]

private lemma mapVal_monPosInterp {A : Type w} {S : Type s} {T : Type t} [Zero S] [Zero T]
    (f : S → T) (hf0 : f 0 = 0) (rVal : A → S) :
    (monPosInterp rVal).mapVal f = monPosInterp (f ∘ rVal) :=
  DFunLike.ext _ _ fun ⟨arity, rel, pos, _⟩ ↦ match arity, rel with
    | 1, () => by cases pos <;> simp [hf0]

private def monPosLit : NNFFormula monadicLang 1 := .lit ⟨1, (), true, fun _ ↦ Fin.last 0⟩

@[simp] private lemma qr_monPosLit : monPosLit.qr = 0 := by simp [monPosLit]

@[simp] private lemma evalFin_monPosLit_snoc {A : Type w} [Fintype A] {S : Type s} [CommSemiring S]
    (π : Interp monadicLang A S) (x : A) :
    π.evalFin monPosLit (Fin.snoc Fin.elim0 x) = π ⟨1, (), true, fun _ ↦ x⟩ := by
  rw [monPosLit, Interp.evalFin_lit]
  exact congrArg π (instLiteral_map_unary_snoc (L := monadicLang) () true _ x)

@[simp] private lemma eval_monPosLit_snoc {A : Type w} {S : Type s} [InfinitarySemiring S]
    (π : Interp monadicLang A S) (x : A) :
    π.eval monPosLit (Fin.snoc Fin.elim0 x) = π ⟨1, (), true, fun _ ↦ x⟩ := by
  rw [monPosLit, Interp.eval_lit]
  exact congrArg π (instLiteral_map_unary_snoc (L := monadicLang) () true _ x)

private lemma localIso_elim0_monadic {A : Type w} {B : Type w'} {S : Type s}
    (πA : Interp monadicLang A S) (πB : Interp monadicLang B S) :
    Interp.LocalIso πA Fin.elim0 πB Fin.elim0 :=
  Interp.localIso_iff.mpr ⟨fun i ↦ i.elim0, fun ⟨arity, rel, _, args⟩ ↦
    match arity, rel with | 1, () => (args 0).elim0⟩

private lemma localIso_snoc_monadic {A : Type w} {B : Type w'} {S : Type s}
    {πA : Interp monadicLang A S} {πB : Interp monadicLang B S} {x : A} {y : B}
    (hp : πA ⟨1, (), true, fun _ ↦ x⟩ = πB ⟨1, (), true, fun _ ↦ y⟩)
    (hn : πA ⟨1, (), false, fun _ ↦ x⟩ = πB ⟨1, (), false, fun _ ↦ y⟩) :
    Interp.LocalIso πA (Fin.snoc Fin.elim0 x) πB (Fin.snoc Fin.elim0 y) := by
  refine Interp.localIso_iff.mpr ⟨fun i j ↦ by simp [Fin.eq_zero i, Fin.eq_zero j],
    fun ⟨arity, rel, pos, args⟩ ↦ ?_⟩
  match arity, rel with
  | 1, () =>
    have hA : (⟨1, (), pos, args⟩ : InstLiteral monadicLang (Fin 1)).map
        (Fin.snoc (α := fun _ ↦ A) Fin.elim0 x) = ⟨1, (), pos, fun _ ↦ x⟩ :=
      instLiteral_map_unary_snoc (L := monadicLang) () pos args x
    have hB : (⟨1, (), pos, args⟩ : InstLiteral monadicLang (Fin 1)).map
        (Fin.snoc (α := fun _ ↦ B) Fin.elim0 y) = ⟨1, (), pos, fun _ ↦ y⟩ :=
      instLiteral_map_unary_snoc (L := monadicLang) () pos args y
    rw [hA, hB]; cases pos <;> assumption

private lemma not_efWin_one_monadic {A : Type w} {B : Type w'} {S : Type s}
    (πA : Interp monadicLang A S) (πB : Interp monadicLang B S) (x₀ : A)
    (hdiff : ∀ y : B, πA ⟨1, (), true, fun _ ↦ x₀⟩ ≠ πB ⟨1, (), true, fun _ ↦ y⟩) :
    ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0 := fun hwin ↦ by
  obtain ⟨y, hy⟩ := (efWin_succ 0 πA Fin.elim0 πB Fin.elim0).mp hwin |>.2.1 x₀
  rw [efWin_zero] at hy
  have hl := (Interp.localIso_iff.mp hy).2 ⟨1, (), true, fun _ ↦ 0⟩
  have h1 : (⟨1, (), true, fun _ ↦ (0 : Fin 1)⟩ : InstLiteral monadicLang (Fin 1)).map
      (Fin.snoc (α := fun _ ↦ A) Fin.elim0 x₀) = ⟨1, (), true, fun _ ↦ x₀⟩ :=
    instLiteral_map_unary_snoc (L := monadicLang) () true _ x₀
  have h2 : (⟨1, (), true, fun _ ↦ (0 : Fin 1)⟩ : InstLiteral monadicLang (Fin 1)).map
      (Fin.snoc (α := fun _ ↦ B) Fin.elim0 y) = ⟨1, (), true, fun _ ↦ y⟩ :=
    instLiteral_map_unary_snoc (L := monadicLang) () true _ y
  rw [h1, h2] at hl; exact hdiff y hl

private def comapInterp {L : Language.{u, v}} {A : Type w} {A' : Type w'} {S : Type s}
    (e : A' → A) (π : Interp L A S) : Interp L A' S where
  val l := π (l.map e)

private lemma comapInterp_isModelDefining {L : Language.{u, v}} {A : Type w} {A' : Type w'}
    {S : Type s} [Zero S] {e : A' → A} {π : Interp L A S} (hπ : π.IsModelDefining) :
    (comapInterp e π).IsModelDefining :=
  Interp.isModelDefining_iff.mpr fun l ↦ (Interp.isModelDefining_iff.mp hπ) (l.map e)

private def comapInterp_iso {L : Language.{u, v}} {A : Type w} {A' : Type w'} {S : Type s}
    (e : A' ≃ A) (π : Interp L A S) : Interp.Iso (comapInterp e π) π := ⟨e, fun _ ↦ rfl⟩

private lemma efWin_comap_equiv {L : Language.{u, v}} {A : Type w} {A' : Type w'}
    {B : Type w} {B' : Type w'} {S : Type s} (eA : A' ≃ A) (eB : B' ≃ B)
    (πA : Interp L A S) (πB : Interp L B S) :
    ∀ {m k : ℕ} {a : Fin k → A'} {b : Fin k → B'},
      EFWin m (comapInterp eA πA) a (comapInterp eB πB) b → EFWin m πA (eA ∘ a) πB (eB ∘ b)
  | 0, _, a, b, h => by
    rw [efWin_zero] at h ⊢; obtain ⟨heq, hlit⟩ := Interp.localIso_iff.mp h
    refine Interp.localIso_iff.mpr ⟨fun i j ↦ ?_, fun l ↦ ?_⟩
    · simpa only [Function.comp_apply, eA.injective.eq_iff, eB.injective.eq_iff] using heq i j
    · simpa [comapInterp, InstLiteral.map_comp] using hlit l
  | m + 1, _, a, b, h => by
    rw [efWin_succ] at h ⊢
    refine ⟨(efWin_zero _ _ _ _).mp
        (efWin_comap_equiv eA eB πA πB (m := 0) ((efWin_zero _ _ _ _).mpr h.1)),
      fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y', hy'⟩ := h.2.1 (eA.symm x); refine ⟨eB y', ?_⟩
      have hr := efWin_comap_equiv eA eB πA πB hy'
      rwa [equiv_comp_snoc eA, eA.apply_symm_apply, equiv_comp_snoc eB] at hr
    · obtain ⟨x', hx'⟩ := h.2.2 (eB.symm y); refine ⟨eA x', ?_⟩
      have hr := efWin_comap_equiv eA eB πA πB hx'
      rwa [equiv_comp_snoc eA, equiv_comp_snoc eB, eB.apply_symm_apply] at hr

private lemma ulift_rank_setup {L : Language.{0, 0}}
    {A B : Type} [Fintype A] [Fintype B] {S : Type s} [CommSemiring S]
    (πA : Interp L A S) (πB : Interp L B S)
    (hnowin : ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0) :
    (∀ m : ℕ, 1 ≤ m →
      ¬ EFWin m (comapInterp (Equiv.ulift : ULift.{s} A ≃ A) πA) Fin.elim0
        (comapInterp (Equiv.ulift : ULift.{s} B ≃ B) πB) Fin.elim0) ∧
    (∀ {m : ℕ}, Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 →
      Interp.RankEquivFin m (comapInterp (Equiv.ulift : ULift.{s} A ≃ A) πA) Fin.elim0
        (comapInterp (Equiv.ulift : ULift.{s} B ≃ B) πB) Fin.elim0) := by
  have he0 {X : Type} (e : ULift.{s} X ≃ X) :
      (e ∘ (Fin.elim0 : Fin 0 → ULift.{s} X)) = Fin.elim0 := funext fun i ↦ i.elim0
  refine ⟨fun m hm hw ↦ ?_, fun hr ↦ ?_⟩
  · have hw1 := efWin_comap_equiv Equiv.ulift Equiv.ulift πA πB (hw.mono hm)
    rw [he0, he0] at hw1; exact hnowin hw1
  · rw [Interp.rankEquivFin_def] at hr ⊢; intro φ hqr
    rw [(comapInterp_iso Equiv.ulift πA).evalFin_eq, (comapInterp_iso Equiv.ulift πB).evalFin_eq,
      he0, he0]
    exact hr φ hqr

private lemma not_finCompletes_of_rank {L : Language.{0, 0}} [L.IsRelational]
    [Finite (Σ k, L.Relations k)] {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {S : Type s} [CommSemiring S] (πA : Interp L A S) (πB : Interp L B S)
    (hA : πA.IsModelDefining) (hB : πB.IsModelDefining)
    (hnowin : ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0) :
    (∀ {m : ℕ}, 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 → ¬ GmCompleteFin S m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 →
      ¬ CGmCompleteFin S n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 → ¬ BGmCompleteFin S m) ∧
    (Interp.ElemEquivFin πA Fin.elim0 πB Fin.elim0 → ¬ GCompleteFin S) := by
  let πA' := comapInterp (Equiv.ulift : ULift.{s} A ≃ A) πA
  let πB' := comapInterp (Equiv.ulift : ULift.{s} B ≃ B) πB
  have hA' : πA'.IsModelDefining := comapInterp_isModelDefining hA
  have hB' : πB'.IsModelDefining := comapInterp_isModelDefining hB
  obtain ⟨hnowin', hreq'⟩ := ulift_rank_setup πA πB hnowin
  refine ⟨fun hm hr hc ↦ hnowin' _ hm (hc πA' πB' hA' hB' (hreq' hr)),
    fun hn hm hr hc ↦ hnowin' _ hm ((hc πA' πB' hA' hB' (hreq' hr)).efWin hn),
    fun hm hr hc ↦ hnowin' _ hm (hc πA' πB' hA' hB' (hreq' hr)).efWin,
    fun he hc ↦ hnowin' 1 le_rfl ((efUnrestrictedWin_iff.mp (hc πA' πB' hA' hB'
      ((Interp.elemEquivFin_def _ _ _ _).mpr fun φ ↦
        (Interp.rankEquivFin_def _ _ _ _ _).mp (hreq' ((Interp.rankEquivFin_def _ _ _ _ _).mpr
          fun ψ _ ↦ (Interp.elemEquivFin_def _ _ _ _).mp he ψ)) φ le_rfl))) 1)⟩

private lemma not_infCompletes_of_rank {L : Language.{0, 0}} [L.IsRelational]
    [Finite (Σ k, L.Relations k)] {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {S : Type s} [InfinitarySemiring S] (πA : Interp L A S) (πB : Interp L B S)
    (hA : πA.IsModelDefining) (hB : πB.IsModelDefining)
    (hnowin : ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0) :
    (∀ {m : ℕ}, 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 → ¬ GmComplete S m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 →
      ¬ CGmComplete S n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 → ¬ BGmComplete S m) ∧
    (Interp.ElemEquivFin πA Fin.elim0 πB Fin.elim0 → ¬ GComplete S) := by
  let πA' := comapInterp (Equiv.ulift : ULift.{s} A ≃ A) πA
  let πB' := comapInterp (Equiv.ulift : ULift.{s} B ≃ B) πB
  have hA' : πA'.IsModelDefining := comapInterp_isModelDefining hA
  have hB' : πB'.IsModelDefining := comapInterp_isModelDefining hB
  obtain ⟨hnowin', hreq'⟩ := ulift_rank_setup πA πB hnowin
  have hri {m : ℕ} (hr : Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0) :
      Interp.RankEquiv m πA' Fin.elim0 πB' Fin.elim0 :=
    (Interp.rankEquiv_eq_rankEquivFin m πA' Fin.elim0 πB' Fin.elim0).mpr (hreq' hr)
  refine ⟨fun hm hr hc ↦ hnowin' _ hm (hc πA' πB' hA' hB' (hri hr)),
    fun hn hm hr hc ↦ hnowin' _ hm ((hc πA' πB' hA' hB' (hri hr)).efWin hn),
    fun hm hr hc ↦ hnowin' _ hm (hc πA' πB' hA' hB' (hri hr)).efWin,
    fun he hc ↦ hnowin' 1 le_rfl ((efUnrestrictedWin_iff.mp (hc πA' πB' hA' hB'
      ((Interp.elemEquiv_def _ _ _ _).mpr fun φ ↦ by
        rw [Interp.eval_eq_evalFin, Interp.eval_eq_evalFin]
        exact (Interp.rankEquivFin_def _ _ _ _ _).mp (hreq'
          ((Interp.rankEquivFin_def _ _ _ _ _).mpr fun ψ _ ↦
            (Interp.elemEquivFin_def _ _ _ _).mp he ψ)) φ le_rfl))) 1)⟩

end SharedHelpers

/-! ### Classical Ehrenfeucht–Fraïssé theorem and `BoolSemiring` completeness (L304–323) -/

section ClassicalEF

/-- Over a relational language, local isomorphism of `Interp.ofStructure` coincides with
`TauCeti.SameAtomicType`. -/
theorem localIso_ofStructure_iff_sameAtomicType {L : Language.{u, v}} [L.IsRelational]
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] {n : ℕ}
    (a : Fin n → A) (b : Fin n → B) :
    Interp.LocalIso (Interp.ofStructure L A) a (Interp.ofStructure L B) b ↔
      TauCeti.SameAtomicType (L := L) a b := by
  rw [Interp.localIso_iff, TauCeti.sameAtomicType_iff]
  refine and_congr Iff.rfl ⟨fun h k r f ↦ ?_, fun h ⟨k, r, pos, f⟩ ↦ ?_⟩
  · have ht := h ⟨k, r, true, f⟩
    change Interp.ofStructure L A ⟨k, r, true, a ∘ f⟩ =
      Interp.ofStructure L B ⟨k, r, true, b ∘ f⟩ at ht
    simp only [Interp.ofStructure_apply_true] at ht
    by_cases hA : Language.Structure.RelMap r (a ∘ f) <;>
      by_cases hB : Language.Structure.RelMap r (b ∘ f) <;> simp [hA, hB] at ht ⊢
  · change Interp.ofStructure L A ⟨k, r, pos, a ∘ f⟩ =
      Interp.ofStructure L B ⟨k, r, pos, b ∘ f⟩
    cases pos
    · simp only [Interp.ofStructure_apply_false]
      by_cases hA : Language.Structure.RelMap r (a ∘ f)
      · simp [hA, (h r f).mp hA]
      · have hB : ¬ Language.Structure.RelMap r (b ∘ f) := fun hb ↦ hA ((h r f).mpr hb)
        simp [hA, hB]
    · simp only [Interp.ofStructure_apply_true]
      by_cases hA : Language.Structure.RelMap r (a ∘ f)
      · simp [hA, (h r f).mp hA]
      · have hB : ¬ Language.Structure.RelMap r (b ∘ f) := fun hb ↦ hA ((h r f).mpr hb)
        simp [hA, hB]

/-- Existence of a winning `m`-round Duplicator strategy in `EFWin` on `Interp.ofStructure`
coincides with `Nonempty (TauCeti.EFStrategy L m a b)`. -/
theorem efWin_ofStructure_iff_nonempty_efStrategy {L : Language.{u, v}} [L.IsRelational]
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B] :
    ∀ (m : ℕ) {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      EFWin m (Interp.ofStructure L A) a (Interp.ofStructure L B) b ↔
        Nonempty (TauCeti.EFStrategy L m a b)
  | 0, _, a, b => by
    rw [efWin_zero, localIso_ofStructure_iff_sameAtomicType]
    exact ⟨fun h ↦ ⟨.zero h⟩, fun ⟨s⟩ ↦ match s with | .zero h => h⟩
  | m + 1, _, a, b => by
    rw [efWin_succ, localIso_ofStructure_iff_sameAtomicType]
    constructor
    · rintro ⟨hloc, hf, hb⟩; choose fy hfy using hf; choose gx hgx using hb
      exact ⟨.succ hloc fy gx
        (fun x ↦ Classical.choice
          ((efWin_ofStructure_iff_nonempty_efStrategy m (Fin.snoc a x) (Fin.snoc b (fy x))).mp
            (hfy x)))
        (fun y ↦ Classical.choice
          ((efWin_ofStructure_iff_nonempty_efStrategy m (Fin.snoc a (gx y)) (Fin.snoc b y)).mp
            (hgx y)))⟩
    · rintro ⟨s⟩; cases s with
      | succ hloc fy gx fc gc =>
        exact ⟨hloc,
          fun x ↦ ⟨fy x,
            (efWin_ofStructure_iff_nonempty_efStrategy m (Fin.snoc a x) (Fin.snoc b (fy x))).mpr
              ⟨fc x⟩⟩,
          fun y ↦ ⟨gx y,
            (efWin_ofStructure_iff_nonempty_efStrategy m (Fin.snoc a (gx y)) (Fin.snoc b y)).mpr
              ⟨gc y⟩⟩⟩

/-- **Classical Ehrenfeucht–Fraïssé Theorem (Tuple Version)**: four-way TFAE over any finite
relational vocabulary (`BrinkeGraedelMrkonjic.tex` L304–323). -/
theorem efWin_tfae_ofStructure {L : Language.{u, v}} [L.IsRelational]
    [Finite (Σ k, L.Relations k)] {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (m : ℕ) {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    [Interp.RankEquiv m (Interp.ofStructure L A) a (Interp.ofStructure L B) b,
     EFWin m (Interp.ofStructure L A) a (Interp.ofStructure L B) b,
     Nonempty (TauCeti.EFStrategy L m a b),
     (Interp.ofStructure L B).eval
       (BoundedFormula.toNNFFormula (L.hintikkaFormula m a) true) b = 1].TFAE := by
  have ht := Language.ehrenfeucht_fraisse_tfae.{u, v, w, w', 0} (L := L) m a b
  tfae_have 1 ↔ 3 := by rw [rankEquiv_ofStructure_iff_boundedRankEquiv]; exact ht.out 3 2
  tfae_have 2 ↔ 3 := efWin_ofStructure_iff_nonempty_efStrategy m a b
  tfae_have 3 ↔ 4 := by
    rw [eval_toNNFFormula_eq_one_iff]; simpa only [↓reduceIte] using ht.out 2 4
  tfae_finish

/-- **Classical Ehrenfeucht–Fraïssé Theorem (Sentence Version)**: four-way TFAE connecting
`RankEquiv`, `EFWin`, `BackAndForthSystem`, and Hintikka formula (`L304–323`). -/
theorem efWin_elim0_tfae_ofStructure {L : Language.{u, v}} [L.IsRelational]
    [Finite (Σ k, L.Relations k)] {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (m : ℕ) :
    [Interp.RankEquiv m (Interp.ofStructure L A) Fin.elim0 (Interp.ofStructure L B) Fin.elim0,
     EFWin m (Interp.ofStructure L A) Fin.elim0 (Interp.ofStructure L B) Fin.elim0,
     Nonempty (BackAndForthSystem m (Interp.ofStructure L A) (Interp.ofStructure L B)),
     (Interp.ofStructure L B).eval
       (BoundedFormula.toNNFFormula (L.hintikkaFormula m (Fin.elim0 : Fin 0 → A)) true)
       Fin.elim0 = 1].TFAE := by
  have ht := efWin_tfae_ofStructure (L := L) (A := A) (B := B) m Fin.elim0 Fin.elim0
  tfae_have 1 ↔ 2 := ht.out 1 2
  tfae_have 2 ↔ 3 := efWin_elim0_iff_nonempty_backAndForthSystem m _ _
  tfae_have 2 ↔ 4 := ht.out 2 4
  tfae_finish

/-- On model-defining `BoolSemiring`-interpretations over a finite relational language, `G_m`
coincides with `≡_m` (`L350`). -/
theorem efWin_iff_rankEquiv_bool_of_isModelDefining {L : Language.{u, v}} [L.IsRelational]
    [Finite (Σ k, L.Relations k)] {A : Type w} {B : Type w'} (m : ℕ) {n : ℕ}
    {πA : Interp L A BoolSemiring} {πB : Interp L B BoolSemiring}
    (hA : πA.IsModelDefining) (hB : πB.IsModelDefining) (a : Fin n → A) (b : Fin n → B) :
    EFWin m πA a πB b ↔ Interp.RankEquiv m πA a πB b := by
  rw [← Interp.ofStructure_toStructure hA, ← Interp.ofStructure_toStructure hB]
  let _ : L.Structure A := πA.toStructure; let _ : L.Structure B := πB.toStructure
  exact (efWin_tfae_ofStructure m a b).out 2 1

/-- Finitary `G_m` vs `≡_m` on finite model-defining `BoolSemiring`-interpretations. -/
theorem efWin_iff_rankEquivFin_bool_of_isModelDefining {L : Language.{u, v}} [L.IsRelational]
    [Finite (Σ k, L.Relations k)] {A : Type w} {B : Type w'} [Fintype A] [Fintype B]
    (m : ℕ) {n : ℕ} {πA : Interp L A BoolSemiring} {πB : Interp L B BoolSemiring}
    (hA : πA.IsModelDefining) (hB : πB.IsModelDefining) (a : Fin n → A) (b : Fin n → B) :
    EFWin m πA a πB b ↔ Interp.RankEquivFin m πA a πB b :=
  (efWin_iff_rankEquiv_bool_of_isModelDefining m hA hB a b).trans
    (Interp.rankEquiv_eq_rankEquivFin m πA a πB b)

theorem gmSound_boolSemiring (m : ℕ) : GmSound BoolSemiring m :=
  fun _ _ _ _ _ _ _ _ _ hA hB hw ↦
    (efWin_iff_rankEquiv_bool_of_isModelDefining m hA hB Fin.elim0 Fin.elim0).mp hw

theorem gmComplete_boolSemiring (m : ℕ) : GmComplete BoolSemiring m :=
  fun _ _ _ _ _ _ _ _ _ hA hB hreq ↦
    (efWin_iff_rankEquiv_bool_of_isModelDefining m hA hB Fin.elim0 Fin.elim0).mpr hreq

theorem gmSoundFin_boolSemiring (m : ℕ) : GmSoundFin BoolSemiring m :=
  fun _ _ _ _ _ _ _ _ _ _ _ hA hB hw ↦
    (efWin_iff_rankEquivFin_bool_of_isModelDefining m hA hB Fin.elim0 Fin.elim0).mp hw

theorem gmCompleteFin_boolSemiring (m : ℕ) : GmCompleteFin BoolSemiring m :=
  fun _ _ _ _ _ _ _ _ _ _ _ hA hB hreq ↦
    (efWin_iff_rankEquivFin_bool_of_isModelDefining m hA hB Fin.elim0 Fin.elim0).mpr hreq

theorem gSound_boolSemiring : GSound BoolSemiring :=
  gSound_of_forall_gmSound gmSound_boolSemiring

theorem gComplete_boolSemiring : GComplete BoolSemiring :=
  fun _ _ _ _ _ _ _ πA πB hA hB heq ↦ efUnrestrictedWin_iff.mpr fun m ↦
    gmComplete_boolSemiring m πA πB hA hB ((Interp.elemEquiv_iff_forall_rankEquiv.mp heq) m)

theorem gSoundFin_boolSemiring : GSoundFin BoolSemiring := gSoundFin BoolSemiring

theorem gCompleteFin_boolSemiring : GCompleteFin BoolSemiring :=
  fun _ _ _ _ _ _ _ _ _ πA πB hA hB heq ↦ efUnrestrictedWin_iff.mpr fun m ↦
    gmCompleteFin_boolSemiring m πA πB hA hB ((Interp.rankEquivFin_def _ _ _ _ _).mpr fun φ _ ↦
      (Interp.elemEquivFin_def _ _ _ _).mp heq φ)

end ClassicalEF

/-! ### Section 3.1 `𝕎[x, y]` cardinality-threshold example (`L807–833`) -/

section WhyExample

/-- First `𝕎[Bool]`-interpretation on `Fin 1` with `R a₀ = x + y` (`L816–819`). -/
noncomputable def whyExA : Interp monadicLang (Fin 1) (WhySemiring Bool) where
  val l := match l.arity, l.rel, l.args with
    | 1, (), _ => if l.pos then WhySemiring.var false + WhySemiring.var true else 0
/-- Second `𝕎[Bool]`-interpretation on `Fin 2` with `R b_i = x + y` (`L822–825`). -/
noncomputable def whyExB : Interp monadicLang (Fin 2) (WhySemiring Bool) where
  val l := match l.arity, l.rel, l.args with
    | 1, (), _ => if l.pos then WhySemiring.var false + WhySemiring.var true else 0
/-- Third `𝕎[Bool]`-interpretation on `Fin 3` with `R c_i = x + y` (`L828–832`). -/
noncomputable def whyExC : Interp monadicLang (Fin 3) (WhySemiring Bool) where
  val l := match l.arity, l.rel, l.args with
    | 1, (), _ => if l.pos then WhySemiring.var false + WhySemiring.var true else 0

@[simp] theorem whyExA_apply_true (args : Fin 1 → Fin 1) :
    whyExA ⟨1, (), true, args⟩ = WhySemiring.var false + WhySemiring.var true := by rfl
@[simp] theorem whyExA_apply_false (args : Fin 1 → Fin 1) :
    whyExA ⟨1, (), false, args⟩ = 0 := by rfl
@[simp] theorem whyExB_apply_true (args : Fin 1 → Fin 2) :
    whyExB ⟨1, (), true, args⟩ = WhySemiring.var false + WhySemiring.var true := by rfl
@[simp] theorem whyExB_apply_false (args : Fin 1 → Fin 2) :
    whyExB ⟨1, (), false, args⟩ = 0 := by rfl
@[simp] theorem whyExC_apply_true (args : Fin 1 → Fin 3) :
    whyExC ⟨1, (), true, args⟩ = WhySemiring.var false + WhySemiring.var true := by rfl
@[simp] theorem whyExC_apply_false (args : Fin 1 → Fin 3) :
    whyExC ⟨1, (), false, args⟩ = 0 := by rfl

private lemma var_add_var_ne_zero :
    WhySemiring.var false + WhySemiring.var true ≠ (0 : WhySemiring Bool) := fun h ↦ by
  have hm : ({false} : Finset Bool) ∈
      (WhySemiring.var false + WhySemiring.var true : WhySemiring Bool).sets :=
    Or.inl ((WhySemiring.mem_var false {false}).mpr rfl)
  rw [h] at hm; exact WhySemiring.notMem_zero {false} hm

private lemma whyEx_isModelDefining_aux {n : ℕ}
    (π : Interp monadicLang (Fin n) (WhySemiring Bool))
    (ht : ∀ args, π ⟨1, (), true, args⟩ = WhySemiring.var false + WhySemiring.var true)
    (hf : ∀ args, π ⟨1, (), false, args⟩ = 0) : π.IsModelDefining :=
  Interp.isModelDefining_iff.mpr fun ⟨arity, rel, pos, args⟩ ↦ match arity, rel with
    | 1, () => by
      have hn : (⟨1, (), pos, args⟩ : InstLiteral monadicLang (Fin n)).neg =
          ⟨1, (), !pos, args⟩ := rfl
      rw [hn]; cases pos
      · change π ⟨1, (), false, args⟩ = 0 ↔ π ⟨1, (), true, args⟩ ≠ 0
        rw [hf, ht]; exact ⟨fun _ ↦ var_add_var_ne_zero, fun _ ↦ rfl⟩
      · change π ⟨1, (), true, args⟩ = 0 ↔ π ⟨1, (), false, args⟩ ≠ 0
        rw [ht, hf]; exact ⟨fun h ↦ absurd h var_add_var_ne_zero, fun h ↦ absurd rfl h⟩

theorem whyExA_isModelDefining : whyExA.IsModelDefining :=
  whyEx_isModelDefining_aux whyExA whyExA_apply_true whyExA_apply_false
theorem whyExB_isModelDefining : whyExB.IsModelDefining :=
  whyEx_isModelDefining_aux whyExB whyExB_apply_true whyExB_apply_false
theorem whyExC_isModelDefining : whyExC.IsModelDefining :=
  whyEx_isModelDefining_aux whyExC whyExC_apply_true whyExC_apply_false

/-- `whyExA` (`|A| = 1`) and `whyExB` (`|B| = 2`) are separated by `∀ x, R x` (`L816–825`). -/
theorem not_rankEquivFin_one_whyExA_whyExB :
    ¬ Interp.RankEquivFin 1 whyExA Fin.elim0 whyExB Fin.elim0 := fun h ↦ by
  have heq := (Interp.rankEquivFin_def _ _ _ _ _).mp h (.all monPosLit) (by simp)
  simp only [Interp.evalFin_all, evalFin_monPosLit_snoc, whyExA_apply_true, whyExB_apply_true,
    Fin.prod_univ_one, Fin.prod_univ_two] at heq
  have hm : ({false, true} : Finset Bool) ∈
      ((WhySemiring.var false + WhySemiring.var true) *
        (WhySemiring.var false + WhySemiring.var true) : WhySemiring Bool).sets :=
    (WhySemiring.mem_mul_union _ _ _).mpr ⟨{false}, Or.inl ((WhySemiring.mem_var false _).mpr rfl),
      {true}, Or.inr ((WhySemiring.mem_var true _).mpr rfl), rfl⟩
  rw [← heq] at hm; rcases hm with h1 | h2
  · exact absurd (Finset.mem_singleton.mp ((WhySemiring.mem_var false _).mp h1 ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self true))).symm Bool.false_ne_true
  · exact absurd (Finset.mem_singleton.mp ((WhySemiring.mem_var true _).mp h2 ▸
      Finset.mem_insert_self false {true})) Bool.false_ne_true

theorem not_rankEquiv_one_whyExA_whyExB :
    ¬ Interp.RankEquiv 1 whyExA Fin.elim0 whyExB Fin.elim0 := by
  rw [Interp.rankEquiv_eq_rankEquivFin]; exact not_rankEquivFin_one_whyExA_whyExB

private lemma cgWin_two_one_whyExB_whyExC : CGWin 2 1 whyExB Fin.elim0 whyExC Fin.elim0 := by
  rw [cgWin_succ]; refine ⟨localIso_elim0_monadic _ _, fun X _ ↦ ?_, fun Y hY ↦ ?_⟩
  · refine ⟨Fin.castSucc '' X, ⟨Equiv.Set.image Fin.castSucc X (Fin.castSucc_injective 2)⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; refine ⟨x, hx, ?_⟩; rw [cgWin_zero]; exact localIso_snoc_monadic rfl rfl
  · have _ : Finite Y := ENat.card_lt_top.mp (lt_of_le_of_lt hY (ENat.natCast_lt_top 2))
    let _ := Fintype.ofFinite Y; rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at hY
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (by simpa using hY : Fintype.card Y ≤ Fintype.card (Fin 2))
    refine ⟨Set.range e, ⟨(Equiv.ofInjective e e.injective).symm⟩, ?_⟩
    rintro _ ⟨y, rfl⟩; refine ⟨y.1, y.2, ?_⟩; rw [cgWin_zero]; exact localIso_snoc_monadic rfl rfl

/-- `whyExB` (`|B| = 2`) and `whyExC` (`|C| = 3`) are `1`-equivalent via `CG_1^2` (`L822–832`). -/
theorem rankEquivFin_one_whyExB_whyExC :
    Interp.RankEquivFin 1 whyExB Fin.elim0 whyExC Fin.elim0 :=
  cgWin_two_one_whyExB_whyExC.rankEquivFin (by
    simpa using (isInfNIdempotent_card_whySemiring Bool).isFinNIdempotent)

theorem rankEquiv_one_whyExB_whyExC :
    Interp.RankEquiv 1 whyExB Fin.elim0 whyExC Fin.elim0 := by
  rw [Interp.rankEquiv_eq_rankEquivFin]; exact rankEquivFin_one_whyExB_whyExC

end WhyExample

/-! ### Section 3.2: `FreeIdem2`, `π_A^{s,t} ≡ π_B^{s,t}`, and `thm-complIdem` (`L894–937`) -/

section IdemCounter

private lemma pairOr_comm (u v : Bool × Bool) :
    (u.1 || v.1, u.2 || v.2) = (v.1 || u.1, v.2 || u.2) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;> rfl
private lemma pairOr_assoc (u v w : Bool × Bool) :
    ((u.1 || v.1) || w.1, (u.2 || v.2) || w.2) =
      (u.1 || (v.1 || w.1), u.2 || (v.2 || w.2)) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;>
    rcases w with ⟨_ | _, _ | _⟩ <;> rfl
private lemma pairOr_self (u : Bool × Bool) : (u.1 || u.1, u.2 || u.2) = u := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rfl
private lemma pairOr_ff (u : Bool × Bool) : (false || u.1, false || u.2) = u := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rfl
private lemma pairOr_distrib (u v w : Bool × Bool) :
    (u.1 || (v.1 || w.1), u.2 || (v.2 || w.2)) =
      ((u.1 || v.1) || (u.1 || w.1), (u.2 || v.2) || (u.2 || w.2)) := by
  rcases u with ⟨_ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _⟩ <;>
    rcases w with ⟨_ | _, _ | _⟩ <;> rfl
private lemma pairOr_interchange (u₁ u₂ v₁ v₂ : Bool × Bool) :
    ((u₁.1 || u₂.1) || (v₁.1 || v₂.1), (u₁.2 || u₂.2) || (v₁.2 || v₂.2)) =
      ((u₁.1 || v₁.1) || (u₂.1 || v₂.1), (u₁.2 || v₁.2) || (u₂.2 || v₂.2)) := by
  rcases u₁ with ⟨_ | _, _ | _⟩ <;> rcases u₂ with ⟨_ | _, _ | _⟩ <;>
    rcases v₁ with ⟨_ | _, _ | _⟩ <;> rcases v₂ with ⟨_ | _, _ | _⟩ <;> rfl

/-- The free fully idempotent commutative semiring on two generators (`[GraedelMrk21]`). -/
@[ext] structure FreeIdem2 where
  /-- Support of nonempty `∨`-combinations in `{false, true}^2`. -/
  supp : Finset (Bool × Bool)
  /-- Closure under coordinatewise Boolean disjunction. -/
  closed : ∀ u ∈ supp, ∀ v ∈ supp, (u.1 || v.1, u.2 || v.2) ∈ supp
  deriving DecidableEq

namespace FreeIdem2

instance instZero : Zero FreeIdem2 :=
  ⟨⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩⟩
instance instOne : One FreeIdem2 :=
  ⟨⟨{(false, false)}, fun u hu v hv ↦ by simp_all⟩⟩
instance instMul : Mul FreeIdem2 :=
  ⟨fun U V ↦ ⟨Finset.image₂ (fun u v ↦ (u.1 || v.1, u.2 || v.2)) U.supp V.supp, fun x hx y hy ↦ by
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_image₂.mp hx
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Finset.mem_image₂.mp hy
    exact Finset.mem_image₂.mpr ⟨(u₁.1 || v₁.1, u₁.2 || v₁.2), U.closed u₁ hu₁ v₁ hv₁,
      (u₂.1 || v₂.1, u₂.2 || v₂.2), V.closed u₂ hu₂ v₂ hv₂, pairOr_interchange _ _ _ _⟩⟩⟩

private lemma add_closed (U V : FreeIdem2) :
    ∀ x ∈ U.supp ∪ V.supp ∪ (U * V).supp, ∀ y ∈ U.supp ∪ V.supp ∪ (U * V).supp,
      (x.1 || y.1, x.2 || y.2) ∈ U.supp ∪ V.supp ∪ (U * V).supp := by
  intro x hx y hy
  have hm : ∀ a ∈ U.supp, ∀ b ∈ V.supp, (a.1 || b.1, a.2 || b.2) ∈ (U * V).supp :=
    fun a ha b hb ↦ Finset.mem_image₂.mpr ⟨a, ha, b, hb, rfl⟩
  rcases Finset.mem_union.mp hx with hx' | hxM
  · rcases Finset.mem_union.mp hx' with hxU | hxV
    · rcases Finset.mem_union.mp hy with hy' | hyM
      · rcases Finset.mem_union.mp hy' with hyU | hyV
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (U.closed x hxU y hyU))
        · exact Finset.mem_union_right _ (hm x hxU y hyV)
      · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_image₂.mp hyM
        exact Finset.mem_union_right _ (by
          dsimp only; rw [← pairOr_assoc x u v]; exact hm _ (U.closed x hxU u hu) v hv)
    · rcases Finset.mem_union.mp hy with hy' | hyM
      · rcases Finset.mem_union.mp hy' with hyU | hyV
        · exact Finset.mem_union_right _ (pairOr_comm x y ▸ hm y hyU x hxV)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (V.closed x hxV y hyV))
      · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_image₂.mp hyM
        exact Finset.mem_union_right _ (by
          have heq : (x.1 || (u.1 || v.1), x.2 || (u.2 || v.2)) =
              (u.1 || (v.1 || x.1), u.2 || (v.2 || x.2)) :=
            Prod.ext (by rw [Bool.or_left_comm x.1 u.1 v.1, Bool.or_comm x.1 v.1])
              (by rw [Bool.or_left_comm x.2 u.2 v.2, Bool.or_comm x.2 v.2])
          dsimp only; rw [heq]; exact hm u hu _ (V.closed v hv x hxV))
  · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_image₂.mp hxM
    rcases Finset.mem_union.mp hy with hy' | hyM
    · rcases Finset.mem_union.mp hy' with hyU | hyV
      · exact Finset.mem_union_right _ (by
          have heq : ((u.1 || v.1) || y.1, (u.2 || v.2) || y.2) =
              ((y.1 || u.1) || v.1, (y.2 || u.2) || v.2) :=
            Prod.ext (by rw [Bool.or_comm _ y.1, ← Bool.or_assoc y.1 u.1 v.1])
              (by rw [Bool.or_comm _ y.2, ← Bool.or_assoc y.2 u.2 v.2])
          dsimp only; rw [heq]; exact hm _ (U.closed y hyU u hu) v hv)
      · exact Finset.mem_union_right _ (by
          dsimp only; rw [pairOr_assoc u v y]; exact hm u hu _ (V.closed v hv y hyV))
    · exact Finset.mem_union_right _ ((U * V).closed _ hxM _ hyM)

instance instAdd : Add FreeIdem2 :=
  ⟨fun U V ↦ ⟨U.supp ∪ V.supp ∪ (U * V).supp, by exact add_closed U V⟩⟩

@[simp] theorem notMem_zero (p : Bool × Bool) : p ∉ (0 : FreeIdem2).supp :=
  Finset.notMem_empty p
@[simp] theorem mem_one (p : Bool × Bool) : p ∈ (1 : FreeIdem2).supp ↔ p = (false, false) :=
  Finset.mem_singleton
@[simp] theorem mem_mul (U V : FreeIdem2) (p : Bool × Bool) :
    p ∈ (U * V).supp ↔ ∃ u ∈ U.supp, ∃ v ∈ V.supp, (u.1 || v.1, u.2 || v.2) = p :=
  Finset.mem_image₂
@[simp] theorem mem_add (U V : FreeIdem2) (p : Bool × Bool) :
    p ∈ (U + V).supp ↔ p ∈ U.supp ∨ p ∈ V.supp ∨ p ∈ (U * V).supp := by
  change p ∈ U.supp ∪ V.supp ∪ (U * V).supp ↔ _
  simp only [Finset.mem_union, or_assoc]

private lemma mul_comm_aux (U V : FreeIdem2) : U * V = V * U := by
  ext p; simp only [mem_mul]
  exact ⟨fun ⟨u, hu, v, hv, hp⟩ ↦ ⟨v, hv, u, hu, (pairOr_comm v u).trans hp⟩,
    fun ⟨v, hv, u, hu, hp⟩ ↦ ⟨u, hu, v, hv, (pairOr_comm u v).trans hp⟩⟩

private lemma mul_assoc_aux (U V W : FreeIdem2) : U * V * W = U * (V * W) := by
  ext p; simp only [mem_mul]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩
    exact ⟨u, hu, (v.1 || w.1, v.2 || w.2), ⟨v, hv, w, hw, rfl⟩,
      by dsimp only; exact (pairOr_assoc u v w).symm⟩
  · rintro ⟨u, hu, _, ⟨v, hv, w, hw, rfl⟩, rfl⟩
    exact ⟨(u.1 || v.1, u.2 || v.2), ⟨u, hu, v, hv, rfl⟩, w, hw,
      by dsimp only; exact pairOr_assoc u v w⟩

private lemma left_distrib_aux (U V W : FreeIdem2) : U * (V + W) = U * V + U * W := by
  ext p; simp only [mem_add, mem_mul]; refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, y, hy, rfl⟩; rcases hy with hyV | hyW | ⟨v, hv, w, hw, rfl⟩
    · exact Or.inl ⟨u, hu, y, hyV, rfl⟩
    · exact Or.inr (Or.inl ⟨u, hu, y, hyW, rfl⟩)
    · exact Or.inr (Or.inr ⟨(u.1 || v.1, u.2 || v.2), ⟨u, hu, v, hv, rfl⟩,
        (u.1 || w.1, u.2 || w.2), ⟨u, hu, w, hw, rfl⟩,
        by dsimp only; exact (pairOr_distrib u v w).symm⟩)
  · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, w, hw, rfl⟩ |
        ⟨_, ⟨u₁, hu₁, v, hv, rfl⟩, _, ⟨u₂, hu₂, w, hw, rfl⟩, rfl⟩)
    · exact ⟨u, hu, v, Or.inl hv, rfl⟩
    · exact ⟨u, hu, w, Or.inr (Or.inl hw), rfl⟩
    · exact ⟨(u₁.1 || u₂.1, u₁.2 || u₂.2), U.closed u₁ hu₁ u₂ hu₂, (v.1 || w.1, v.2 || w.2),
        Or.inr (Or.inr ⟨v, hv, w, hw, rfl⟩),
        by dsimp only; exact pairOr_interchange u₁ u₂ v w⟩

private lemma add_comm_aux (U V : FreeIdem2) : U + V = V + U := by
  ext p; simp only [mem_add, mul_comm_aux U V]; tauto

private lemma add_assoc_aux (U V W : FreeIdem2) : U + V + W = U + (V + W) := by
  ext p
  have hR : (U + V) * W = U * W + V * W := by
    rw [mul_comm_aux, left_distrib_aux, mul_comm_aux W U, mul_comm_aux W V]
  have hmemR := congrArg (fun Z : FreeIdem2 ↦ p ∈ Z.supp) hR
  have hmemL := congrArg (fun Z : FreeIdem2 ↦ p ∈ Z.supp) (left_distrib_aux U V W)
  simp only [mem_add] at hmemR hmemL ⊢
  rw [hmemR, hmemL]; clear hmemR hmemL hR
  have hC1 : p ∈ (U * W * (V * W)).supp ↔ p ∈ (U * V * W).supp := by
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · simp only [mem_mul] at hm
      obtain ⟨_, ⟨u, hu, w₁, hw₁, rfl⟩, _, ⟨v, hv, w₂, hw₂, rfl⟩, rfl⟩ := hm
      simp only [mem_mul]
      exact ⟨(u.1 || v.1, u.2 || v.2), ⟨u, hu, v, hv, rfl⟩,
        (w₁.1 || w₂.1, w₁.2 || w₂.2), W.closed w₁ hw₁ w₂ hw₂,
        by dsimp only; exact pairOr_interchange _ _ _ _⟩
    · simp only [mem_mul] at hm
      obtain ⟨_, ⟨u, hu, v, hv, rfl⟩, w, hw, rfl⟩ := hm
      simp only [mem_mul]
      exact ⟨(u.1 || w.1, u.2 || w.2), ⟨u, hu, w, hw, rfl⟩,
        (v.1 || w.1, v.2 || w.2), ⟨v, hv, w, hw, rfl⟩,
        by dsimp only; rw [← pairOr_interchange u v w w, Bool.or_self, Bool.or_self]⟩
  have hC2 : p ∈ (U * V * (U * W)).supp ↔ p ∈ (U * V * W).supp := by
    rw [mul_assoc_aux U V W]; refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · simp only [mem_mul] at hm
      obtain ⟨_, ⟨u₁, hu₁, v, hv, rfl⟩, _, ⟨u₂, hu₂, w, hw, rfl⟩, rfl⟩ := hm
      simp only [mem_mul]
      exact ⟨(u₁.1 || u₂.1, u₁.2 || u₂.2), U.closed u₁ hu₁ u₂ hu₂,
        (v.1 || w.1, v.2 || w.2), ⟨v, hv, w, hw, rfl⟩,
        by dsimp only; exact (pairOr_interchange _ _ _ _).symm⟩
    · simp only [mem_mul] at hm
      obtain ⟨u, hu, _, ⟨v, hv, w, hw, rfl⟩, rfl⟩ := hm
      simp only [mem_mul]
      exact ⟨(u.1 || v.1, u.2 || v.2), ⟨u, hu, v, hv, rfl⟩,
        (u.1 || w.1, u.2 || w.2), ⟨u, hu, w, hw, rfl⟩,
        by dsimp only; rw [← pairOr_interchange u u v w, Bool.or_self, Bool.or_self]⟩
  rw [hC1, hC2]; tauto

private lemma one_mul_aux (U : FreeIdem2) : 1 * U = U := by
  ext p; simp only [mem_mul, mem_one]
  exact ⟨fun ⟨_, hu, v, hv, hp⟩ ↦ by subst hu; exact (pairOr_ff v).symm.trans hp ▸ hv,
    fun hp ↦ ⟨(false, false), rfl, p, hp, pairOr_ff p⟩⟩

instance instCommSemiring : CommSemiring FreeIdem2 where
  add_assoc := by exact add_assoc_aux
  add_comm := by exact add_comm_aux
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec
  npow := npowRec
  mul_assoc := by exact mul_assoc_aux
  mul_comm := by exact mul_comm_aux
  one_mul := by exact one_mul_aux
  mul_one U := by exact (mul_comm_aux U 1).trans (one_mul_aux U)
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp
  left_distrib := by exact left_distrib_aux
  right_distrib U V W := by
    exact (mul_comm_aux (U + V) W).trans ((left_distrib_aux W U V).trans
      (by rw [mul_comm_aux W U, mul_comm_aux W V]))

instance instPartialOrder : PartialOrder FreeIdem2 :=
  PartialOrder.lift supp fun _ _ ↦ FreeIdem2.ext

@[simp] theorem le_iff {U V : FreeIdem2} : U ≤ V ↔ U.supp ⊆ V.supp := by rfl

private lemma exists_add_aux {U V : FreeIdem2} (h : U ≤ V) : U + V = V := by
  ext p; simp only [mem_add, mem_mul]
  exact ⟨fun hp ↦ by
      rcases hp with hU | hV | ⟨u, hu, v, hv, rfl⟩
      · exact h hU
      · exact hV
      · exact V.closed u (h hu) v hv,
    fun hp ↦ Or.inr (Or.inl hp)⟩

instance instCanonicallyOrderedAdd : CanonicallyOrderedAdd FreeIdem2 where
  exists_add_of_le {_ V} h := ⟨V, by exact (exists_add_aux h).symm⟩
  le_self_add U V p hp := (mem_add U V p).mpr (Or.inl hp)
  le_add_self U V p hp := (mem_add V U p).mpr (Or.inr (Or.inl hp))

instance instNontrivial : Nontrivial FreeIdem2 :=
  ⟨⟨0, 1, fun h ↦ by
    have hm : (false, false) ∈ (1 : FreeIdem2).supp := (mem_one _).mpr rfl
    rw [← h] at hm; exact notMem_zero _ hm⟩⟩

end FreeIdem2

theorem isFullyIdempotent_freeIdem2 : IsFullyIdempotent FreeIdem2 := by
  rw [isFullyIdempotent_iff, isAddIdempotent_iff, isMulIdempotent_iff]
  refine ⟨fun U ↦ FreeIdem2.ext (by
      ext p; simp only [FreeIdem2.mem_add, FreeIdem2.mem_mul]
      exact ⟨fun h ↦ by
          rcases h with h | h | ⟨u, hu, v, hv, rfl⟩
          · exact h
          · exact h
          · exact U.closed u hu v hv,
        Or.inl⟩),
    fun U ↦ FreeIdem2.ext (by
      ext p; simp only [FreeIdem2.mem_mul]
      exact ⟨fun ⟨u, hu, v, hv, hp⟩ ↦ hp ▸ U.closed u hu v hv,
        fun hp ↦ ⟨p, hp, p, hp, pairOr_self p⟩⟩)⟩

private def freeIdemX : FreeIdem2 := ⟨{(true, false)}, fun u hu v hv ↦ by simp_all⟩
private def freeIdemY : FreeIdem2 := ⟨{(false, true)}, fun u hu v hv ↦ by simp_all⟩

private lemma freeIdem_add_add_mul {S : Type s} [CommSemiring S] (h : IsFullyIdempotent S)
    (a b : S) : a + b + a * b = a + b := by
  have ⟨ha, hm⟩ := isFullyIdempotent_iff.mp h
  rw [isAddIdempotent_iff] at ha; rw [isMulIdempotent_iff] at hm
  calc a + b + a * b = a * a + b * b + (a * b + a * b) := by rw [hm a, hm b, ha (a * b)]
    _ = (a + b) * (a + b) := by ring
    _ = a + b := hm (a + b)

private lemma sum_image_idem {S : Type s} [AddCommMonoid S] (h : IsAddIdempotent S)
    {α β : Type*} [DecidableEq β] (A : Finset α) (g : α → β) (f : β → S) :
    (∑ y ∈ A.image g, f y) = ∑ x ∈ A, f (g x) := by
  classical
  rw [isAddIdempotent_iff] at h; induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha, ← ih]; by_cases hg : g a ∈ A.image g
    · rw [Finset.insert_eq_of_mem hg, ← Finset.insert_erase hg,
        Finset.sum_insert (Finset.notMem_erase _ _), ← add_assoc, h (f (g a))]
    · rw [Finset.sum_insert hg]

private lemma sum_union_idem {S : Type s} [AddCommMonoid S] (h : IsAddIdempotent S)
    {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → S) :
    (∑ x ∈ A ∪ B, f x) = (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have hu : A ∪ B = (A.disjSum B).image (Sum.elim id id) := by
    ext x; simp [Finset.mem_disjSum, Sum.exists]
  rw [hu, sum_image_idem h, Finset.sum_disjSum]; rfl

private lemma evalFreeIdem2_mul_supp {S : Type s} [CommSemiring S] (hidem : IsFullyIdempotent S)
    (s t : S) (U V : FreeIdem2) :
    (∑ p ∈ (U * V).supp, (if p.1 then s else 1) * (if p.2 then t else 1)) =
      (∑ p ∈ U.supp, (if p.1 then s else 1) * (if p.2 then t else 1)) *
      (∑ p ∈ V.supp, (if p.1 then s else 1) * (if p.2 then t else 1)) := by
  have ⟨hadd, hmul⟩ := isFullyIdempotent_iff.mp hidem
  rw [isMulIdempotent_iff] at hmul
  have himg : (U * V).supp =
      (U.supp ×ˢ V.supp).image fun ab ↦ (ab.1.1 || ab.2.1, ab.1.2 || ab.2.2) := by
    ext p; simp only [FreeIdem2.mem_mul, Finset.mem_image, Finset.mem_product]
    exact ⟨fun ⟨u, hu, v, hv, hp⟩ ↦ ⟨(u, v), ⟨hu, hv⟩, hp⟩,
      fun ⟨ab, ⟨hu, hv⟩, hp⟩ ↦ ⟨ab.1, hu, ab.2, hv, hp⟩⟩
  have hs (b₁ b₂ : Bool) : (if b₁ || b₂ then s else 1) =
      (if b₁ then s else 1) * (if b₂ then s else 1) := by
    cases b₁ <;> cases b₂ <;> simp [hmul s]
  have ht (b₁ b₂ : Bool) : (if b₁ || b₂ then t else 1) =
      (if b₁ then t else 1) * (if b₂ then t else 1) := by
    cases b₁ <;> cases b₂ <;> simp [hmul t]
  rw [himg, sum_image_idem hadd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  change (if ab.1.1 || ab.2.1 then s else 1) * (if ab.1.2 || ab.2.2 then t else 1) = _
  rw [hs, ht]; ring

/-- Universal evaluation homomorphism `FreeIdem2 →+* S` into any fully idempotent commutative
semiring sending the two generators to `s` and `t`. -/
def evalFreeIdem2 {S : Type s} [CommSemiring S] (hidem : IsFullyIdempotent S) (s t : S) :
    FreeIdem2 →+* S where
  toFun U := ∑ p ∈ U.supp, (if p.1 then s else 1) * (if p.2 then t else 1)
  map_zero' := by rw [show (0 : FreeIdem2).supp = ∅ by ext; simp]; simp
  map_one' := by rw [show (1 : FreeIdem2).supp = {(false, false)} by ext; simp]; simp
  map_mul' U V := evalFreeIdem2_mul_supp hidem s t U V
  map_add' U V := by
    have ⟨hadd, _⟩ := isFullyIdempotent_iff.mp hidem
    rw [show (U + V).supp = U.supp ∪ V.supp ∪ (U * V).supp by ext; simp [or_assoc],
      sum_union_idem hadd, sum_union_idem hadd, evalFreeIdem2_mul_supp hidem s t U V]
    exact freeIdem_add_add_mul hidem _ _

private lemma evalFreeIdem2_x {S : Type s} [CommSemiring S] (hidem : IsFullyIdempotent S)
    (s t : S) : evalFreeIdem2 hidem s t freeIdemX = s := by
  change ∑ p ∈ freeIdemX.supp, _ = s
  rw [show freeIdemX.supp = {(true, false)} by rfl]; simp

private lemma evalFreeIdem2_y {S : Type s} [CommSemiring S] (hidem : IsFullyIdempotent S)
    (s t : S) : evalFreeIdem2 hidem s t freeIdemY = t := by
  change ∑ p ∈ freeIdemY.supp, _ = t
  rw [show freeIdemY.supp = {(false, true)} by rfl]; simp

private def idemTableA {S : Type s} [Zero S] (s t : S) (r pos : Bool) (i : Fin 4) : S :=
  match r, i, pos with
  | false, 0, true => 0 | false, 0, false => s | false, 1, true => s | false, 1, false => 0
  | false, 2, true => t | false, 2, false => 0 | false, 3, true => 0 | false, 3, false => t
  | true, 0, true => t | true, 0, false => 0 | true, 1, true => 0 | true, 1, false => t
  | true, 2, true => s | true, 2, false => 0 | true, 3, true => 0 | true, 3, false => s

private def idemTableB {S : Type s} [Zero S] (s t : S) (r pos : Bool) (i : Fin 4) : S :=
  match r, i, pos with
  | false, 0, true => t | false, 0, false => 0 | false, 1, true => 0 | false, 1, false => t
  | false, 2, true => s | false, 2, false => 0 | false, 3, true => 0 | false, 3, false => s
  | true, 0, true => 0 | true, 0, false => s | true, 1, true => s | true, 1, false => 0
  | true, 2, true => t | true, 2, false => 0 | true, 3, true => 0 | true, 3, false => t

/-- First `[GraedelMrk21, Thm 13]` `{R₁, R₂}`-interpretation `π_A^{s,t}` on `Fin 4` (`L898–910`).
-/
def idemCounterA {S : Type s} [Zero S] (s t : S) : Interp pairUnaryLang (Fin 4) S where
  val l := match l.arity, l.rel, l.args with
    | 1, r, args => idemTableA s t r l.pos (args 0)

/-- Second `[GraedelMrk21, Thm 13]` `{R₁, R₂}`-interpretation `π_B^{s,t}` on `Fin 4` (`L912–924`).
-/
def idemCounterB {S : Type s} [Zero S] (s t : S) : Interp pairUnaryLang (Fin 4) S where
  val l := match l.arity, l.rel, l.args with
    | 1, r, args => idemTableB s t r l.pos (args 0)

private lemma mapVal_idemCounterA {S : Type s} {T : Type t} [Zero S] [Zero T]
    (f : S → T) (hf0 : f 0 = 0) (s t : S) :
    (idemCounterA s t).mapVal f = idemCounterA (f s) (f t) := by
  apply DFunLike.ext; rintro ⟨arity, rel, pos, args⟩
  match arity, rel with
  | 1, r =>
    rw [Interp.mapVal_apply]
    change f (idemTableA s t r pos (args 0)) = idemTableA (f s) (f t) r pos (args 0)
    generalize args 0 = i; cases r <;> cases pos <;> fin_cases i <;> simp [idemTableA, hf0]

private lemma mapVal_idemCounterB {S : Type s} {T : Type t} [Zero S] [Zero T]
    (f : S → T) (hf0 : f 0 = 0) (s t : S) :
    (idemCounterB s t).mapVal f = idemCounterB (f s) (f t) := by
  apply DFunLike.ext; rintro ⟨arity, rel, pos, args⟩
  match arity, rel with
  | 1, r =>
    rw [Interp.mapVal_apply]
    change f (idemTableB s t r pos (args 0)) = idemTableB (f s) (f t) r pos (args 0)
    generalize args 0 = i; cases r <;> cases pos <;> fin_cases i <;> simp [idemTableB, hf0]

theorem idemCounterA_isModelDefining {S : Type s} [Zero S] {s t : S} (hs : s ≠ 0) (ht : t ≠ 0) :
    (idemCounterA s t).IsModelDefining :=
  Interp.isModelDefining_iff.mpr fun ⟨arity, rel, pos, args⟩ ↦ match arity, rel with
    | 1, r => by
      change idemTableA s t r pos (args 0) = 0 ↔ idemTableA s t r (!pos) (args 0) ≠ 0
      generalize args 0 = i; cases r <;> cases pos <;> fin_cases i <;> simp [idemTableA, hs, ht]

theorem idemCounterB_isModelDefining {S : Type s} [Zero S] {s t : S} (hs : s ≠ 0) (ht : t ≠ 0) :
    (idemCounterB s t).IsModelDefining :=
  Interp.isModelDefining_iff.mpr fun ⟨arity, rel, pos, args⟩ ↦ match arity, rel with
    | 1, r => by
      change idemTableB s t r pos (args 0) = 0 ↔ idemTableB s t r (!pos) (args 0) ≠ 0
      generalize args 0 = i; cases r <;> cases pos <;> fin_cases i <;> simp [idemTableB, hs, ht]

theorem not_efWin_one_idemCounter {S : Type s} [Zero S] (s t : S) (hs : s ≠ 0) (ht : t ≠ 0)
    (hne : s ≠ t) : ¬ EFWin 1 (idemCounterA s t) Fin.elim0 (idemCounterB s t) Fin.elim0 :=
  fun hwin ↦ by
    obtain ⟨y, hy⟩ := ((efWin_succ 0 _ _ _ _).mp hwin).2.1 2
    rw [efWin_zero] at hy
    have h1 := (Interp.localIso_iff.mp hy).2 ⟨1, false, true, fun _ ↦ 0⟩
    have h2 := (Interp.localIso_iff.mp hy).2 ⟨1, true, true, fun _ ↦ 0⟩
    have ha (r : Bool) (c : Fin 4) :
        (⟨1, r, true, fun _ ↦ (0 : Fin 1)⟩ : InstLiteral pairUnaryLang (Fin 1)).map
          (Fin.snoc (α := fun _ ↦ Fin 4) Fin.elim0 c) = ⟨1, r, true, fun _ ↦ c⟩ :=
      instLiteral_map_unary_snoc (L := pairUnaryLang) r true _ c
    rw [ha false 2, ha false y] at h1; rw [ha true 2, ha true y] at h2
    change idemTableA s t false true 2 = idemTableB s t false true y at h1
    change idemTableA s t true true 2 = idemTableB s t true true y at h2
    fin_cases y <;> simp only [idemTableA, idemTableB] at h1 h2 <;>
      first | exact ht h1 | exact hs h2 | exact hne h1.symm

private lemma supp_swap_mul (U V : FreeIdem2) :
    ((U * V).supp.image Prod.swap) =
      Finset.image₂ (fun u v ↦ (u.1 || v.1, u.2 || v.2))
        (U.supp.image Prod.swap) (V.supp.image Prod.swap) := by
  ext p; simp only [Finset.mem_image, FreeIdem2.mem_mul, Finset.mem_image₂]
  exact ⟨fun ⟨_, ⟨u, hu, v, hv, hp⟩, hq⟩ ↦ ⟨u.swap, ⟨u, hu, rfl⟩, v.swap, ⟨v, hv, rfl⟩,
      by rw [← hq, ← hp]; rfl⟩,
    fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hq⟩ ↦
      ⟨(u.1 || v.1, u.2 || v.2), ⟨u, hu, v, hv, rfl⟩, by rw [← hq]; rfl⟩⟩

private def swap12Fun (U : FreeIdem2) : FreeIdem2 :=
  ⟨U.supp.image Prod.swap, fun x hx y hy ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(u.1 || v.1, u.2 || v.2), U.closed u hu v hv, rfl⟩⟩

private lemma swap12Fun_supp (U : FreeIdem2) : (swap12Fun U).supp = U.supp.image Prod.swap := rfl

private lemma swap12Fun_invol (U : FreeIdem2) : swap12Fun (swap12Fun U) = U :=
  FreeIdem2.ext (by
    rw [swap12Fun_supp, swap12Fun_supp, Finset.image_image,
      show Prod.swap ∘ Prod.swap = id from funext fun ⟨_, _⟩ ↦ rfl, Finset.image_id])

private def swap12Equiv : FreeIdem2 ≃+* FreeIdem2 where
  toFun := swap12Fun
  invFun := swap12Fun
  left_inv := swap12Fun_invol
  right_inv := swap12Fun_invol
  map_mul' U V := FreeIdem2.ext (supp_swap_mul U V)
  map_add' U V := FreeIdem2.ext (by
    ext p
    have hsm : p ∈ (U * V).supp.image Prod.swap ↔ p ∈ (swap12Fun U * swap12Fun V).supp := by
      rw [supp_swap_mul, FreeIdem2.mem_mul]; simp only [Finset.mem_image₂, swap12Fun_supp]
    rw [swap12Fun_supp, FreeIdem2.mem_add, ← hsm]
    simp only [Finset.mem_image, FreeIdem2.mem_add, swap12Fun_supp]; constructor
    · rintro ⟨a, ha | ha | ha, rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
      · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨a, Or.inl ha, rfl⟩
      · exact ⟨a, Or.inr (Or.inl ha), rfl⟩
      · exact ⟨a, Or.inr (Or.inr ha), rfl⟩)

private lemma swap12Equiv_supp (U : FreeIdem2) :
    (swap12Equiv U).supp = U.supp.image Prod.swap := rfl

private def filterProjHom (f : Bool × Bool → Bool)
    (hf : ∀ u v : Bool × Bool, f (u.1 || v.1, u.2 || v.2) = true ↔ f u = true ∧ f v = true)
    (hff : f (false, false) = true) : FreeIdem2 →+* FreeIdem2 where
  toFun U := ⟨U.supp.filter (f · = true), fun x hx y hy ↦ by
    simp only [Finset.mem_filter] at hx hy ⊢
    exact ⟨U.closed x hx.1 y hy.1, (hf x y).mpr ⟨hx.2, hy.2⟩⟩⟩
  map_zero' := FreeIdem2.ext (by ext; simp)
  map_one' := FreeIdem2.ext (by
    ext p; simp only [Finset.mem_filter, FreeIdem2.mem_one]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ hff⟩⟩)
  map_mul' U V := FreeIdem2.ext (by
    ext p; simp only [Finset.mem_filter, FreeIdem2.mem_mul]
    exact ⟨fun ⟨⟨u, hu, v, hv, hp⟩, hfp⟩ ↦
        ⟨u, ⟨hu, ((hf u v).mp (by rw [hp]; exact hfp)).1⟩,
          v, ⟨hv, ((hf u v).mp (by rw [hp]; exact hfp)).2⟩, hp⟩,
      fun ⟨u, ⟨hu, hfu⟩, v, ⟨hv, hfv⟩, hp⟩ ↦
        ⟨⟨u, hu, v, hv, hp⟩, by rw [← hp]; exact (hf u v).mpr ⟨hfu, hfv⟩⟩⟩)
  map_add' U V := FreeIdem2.ext (by
    ext p; simp only [Finset.mem_filter, FreeIdem2.mem_add, FreeIdem2.mem_mul]
    refine ⟨fun ⟨hp, hfp⟩ ↦ ?_, ?_⟩
    · rcases hp with hU | hV | ⟨u, hu, v, hv, hp'⟩
      · exact Or.inl ⟨hU, hfp⟩
      · exact Or.inr (Or.inl ⟨hV, hfp⟩)
      · exact Or.inr (Or.inr ⟨u, ⟨hu, ((hf u v).mp (by rw [hp']; exact hfp)).1⟩,
          v, ⟨hv, ((hf u v).mp (by rw [hp']; exact hfp)).2⟩, hp'⟩)
    · rintro (⟨hU, hfp⟩ | ⟨hV, hfp⟩ | ⟨u, ⟨hu, hfu⟩, v, ⟨hv, hfv⟩, hp'⟩)
      · exact ⟨Or.inl hU, hfp⟩
      · exact ⟨Or.inr (Or.inl hV), hfp⟩
      · exact ⟨Or.inr (Or.inr ⟨u, hu, v, hv, hp'⟩), by rw [← hp']; exact (hf u v).mpr ⟨hfu, hfv⟩⟩)

private lemma filterProjHom_supp (f : Bool × Bool → Bool)
    (hf : ∀ u v : Bool × Bool, f (u.1 || v.1, u.2 || v.2) = true ↔ f u = true ∧ f v = true)
    (hff : f (false, false) = true) (U : FreeIdem2) :
    (filterProjHom f hf hff U).supp = U.supp.filter (f · = true) := rfl

private def fin4Invol (f : Fin 4 → Fin 4) (hf : ∀ i, f (f i) = i) : Fin 4 ≃ Fin 4 :=
  ⟨f, f, hf, hf⟩

private lemma idemCounter_freeIdem2_elemEquivFin :
    Interp.ElemEquivFin (idemCounterA freeIdemX freeIdemY) Fin.elim0
      (idemCounterB freeIdemX freeIdemY) Fin.elim0 := by
  rw [Interp.elemEquivFin_def]; intro φ
  let proj1 : FreeIdem2 →+* FreeIdem2 := filterProjHom (fun p ↦ !p.2)
    (fun u v ↦ by cases u.2 <;> cases v.2 <;> simp) rfl
  let proj2 : FreeIdem2 →+* FreeIdem2 := filterProjHom (fun p ↦ !p.1)
    (fun u v ↦ by cases u.1 <;> cases v.1 <;> simp) rfl
  have hX : freeIdemX.supp = {(true, false)} := rfl
  have hY : freeIdemY.supp = {(false, true)} := rfl
  have hswapX : swap12Equiv freeIdemX = freeIdemY := FreeIdem2.ext (by
    ext ⟨a, b⟩; change _ ∈ freeIdemX.supp.image Prod.swap ↔ _ ∈ freeIdemY.supp
    rw [hX, hY]; cases a <;> cases b <;> simp)
  have hswapY : swap12Equiv freeIdemY = freeIdemX := FreeIdem2.ext (by
    ext ⟨a, b⟩; change _ ∈ freeIdemY.supp.image Prod.swap ↔ _ ∈ freeIdemX.supp
    rw [hX, hY]; cases a <;> cases b <;> simp)
  have hp1X : proj1 freeIdemX = freeIdemX := FreeIdem2.ext (by
    ext ⟨a, b⟩; change _ ∈ freeIdemX.supp.filter _ ↔ _ ∈ freeIdemX.supp
    rw [hX]; cases a <;> cases b <;> simp)
  have hp1Y : proj1 freeIdemY = 0 := FreeIdem2.ext (by
    ext ⟨a, b⟩; change _ ∈ freeIdemY.supp.filter _ ↔ _ ∈ (0 : FreeIdem2).supp
    rw [hY]; cases a <;> cases b <;> simp)
  have hp2X : proj2 freeIdemX = 0 := FreeIdem2.ext (by
    ext ⟨a, b⟩; change _ ∈ freeIdemX.supp.filter _ ↔ _ ∈ (0 : FreeIdem2).supp
    rw [hX]; cases a <;> cases b <;> simp)
  have hp2Y : proj2 freeIdemY = freeIdemY := FreeIdem2.ext (by
    ext ⟨a, b⟩; change _ ∈ freeIdemY.supp.filter _ ↔ _ ∈ freeIdemY.supp
    rw [hY]; cases a <;> cases b <;> simp)
  let e_st := fin4Invol (fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3) fun i ↦ by fin_cases i <;> rfl
  let e_s := fin4Invol (fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0) fun i ↦ by fin_cases i <;> rfl
  let e_t := fin4Invol (fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1) fun i ↦ by fin_cases i <;> rfl
  have iso_st : Interp.Iso ((idemCounterA freeIdemX freeIdemY).mapVal swap12Equiv.toRingHom)
      (idemCounterB freeIdemX freeIdemY) := ⟨e_st, fun ⟨arity, rel, pos, args⟩ ↦
    match arity, rel with
    | 1, r => by
      rw [Interp.mapVal_apply]
      change swap12Equiv (idemTableA freeIdemX freeIdemY r pos (args 0)) =
        idemTableB freeIdemX freeIdemY r pos (e_st (args 0))
      generalize args 0 = i; cases r <;> cases pos <;> fin_cases i <;>
        simp [idemTableA, idemTableB, e_st, fin4Invol, hswapX, hswapY]⟩
  have iso_s : Interp.Iso ((idemCounterA freeIdemX freeIdemY).mapVal proj1)
      ((idemCounterB freeIdemX freeIdemY).mapVal proj1) := ⟨e_s, fun ⟨arity, rel, pos, args⟩ ↦
    match arity, rel with
    | 1, r => by
      rw [Interp.mapVal_apply, Interp.mapVal_apply]
      change proj1 (idemTableA freeIdemX freeIdemY r pos (args 0)) =
        proj1 (idemTableB freeIdemX freeIdemY r pos (e_s (args 0)))
      generalize args 0 = i; cases r <;> cases pos <;> fin_cases i <;>
        simp [idemTableA, idemTableB, e_s, fin4Invol, hp1X, hp1Y]⟩
  have iso_t : Interp.Iso ((idemCounterA freeIdemX freeIdemY).mapVal proj2)
      ((idemCounterB freeIdemX freeIdemY).mapVal proj2) := ⟨e_t, fun ⟨arity, rel, pos, args⟩ ↦
    match arity, rel with
    | 1, r => by
      rw [Interp.mapVal_apply, Interp.mapVal_apply]
      change proj2 (idemTableA freeIdemX freeIdemY r pos (args 0)) =
        proj2 (idemTableB freeIdemX freeIdemY r pos (e_t (args 0)))
      generalize args 0 = i; cases r <;> cases pos <;> fin_cases i <;>
        simp [idemTableA, idemTableB, e_t, fin4Invol, hp2X, hp2Y]⟩
  have h1 : swap12Equiv.toRingHom ((idemCounterA freeIdemX freeIdemY).evalFin φ Fin.elim0) =
      (idemCounterB freeIdemX freeIdemY).evalFin φ Fin.elim0 := by
    rw [Interp.evalFin_comp, iso_st.evalFin_eq]; congr 1; funext i; exact i.elim0
  have h2 : proj1 ((idemCounterA freeIdemX freeIdemY).evalFin φ Fin.elim0) =
      proj1 ((idemCounterB freeIdemX freeIdemY).evalFin φ Fin.elim0) := by
    rw [Interp.evalFin_comp, Interp.evalFin_comp, iso_s.evalFin_eq]
    congr 1; funext i; exact i.elim0
  have h3 : proj2 ((idemCounterA freeIdemX freeIdemY).evalFin φ Fin.elim0) =
      proj2 ((idemCounterB freeIdemX freeIdemY).evalFin φ Fin.elim0) := by
    rw [Interp.evalFin_comp, Interp.evalFin_comp, iso_t.evalFin_eq]
    congr 1; funext i; exact i.elim0
  ext ⟨a, b⟩; cases a <;> cases b
  · have hmem := congrArg (fun U : FreeIdem2 ↦ (false, false) ∈ U.supp) h1
    change ((false, false) ∈ (swap12Equiv _).supp) = ((false, false) ∈ _) at hmem
    rw [swap12Equiv_supp, Finset.mem_image] at hmem; simpa using hmem
  · have hmem := congrArg (fun U : FreeIdem2 ↦ (false, true) ∈ U.supp) h3
    change ((false, true) ∈ (filterProjHom _ _ _ _).supp) =
      ((false, true) ∈ (filterProjHom _ _ _ _).supp) at hmem
    rw [filterProjHom_supp, filterProjHom_supp] at hmem; simpa using hmem
  · have hmem := congrArg (fun U : FreeIdem2 ↦ (true, false) ∈ U.supp) h2
    change ((true, false) ∈ (filterProjHom _ _ _ _).supp) =
      ((true, false) ∈ (filterProjHom _ _ _ _).supp) at hmem
    rw [filterProjHom_supp, filterProjHom_supp] at hmem; simpa using hmem
  · have hmem := congrArg (fun U : FreeIdem2 ↦ (true, true) ∈ U.supp) h1
    change ((true, true) ∈ (swap12Equiv _).supp) = ((true, true) ∈ _) at hmem
    rw [swap12Equiv_supp, Finset.mem_image] at hmem; simpa using hmem

/-- `[GraedelMrk21, Thm 13]` (`L927`): in any fully idempotent commutative semiring `S`,
`idemCounterA s t` and `idemCounterB s t` are elementarily equivalent for all `s, t : S`. -/
theorem idemCounter_elemEquivFin {S : Type s} [CommSemiring S] (hidem : IsFullyIdempotent S)
    (s t : S) : Interp.ElemEquivFin (idemCounterA s t) Fin.elim0 (idemCounterB s t) Fin.elim0 := by
  let h := evalFreeIdem2 hidem s t
  have hx := evalFreeIdem2_x hidem s t; have hy := evalFreeIdem2_y hidem s t
  have hA : (idemCounterA freeIdemX freeIdemY).mapVal h = idemCounterA s t := by
    rw [mapVal_idemCounterA h h.map_zero, hx, hy]
  have hB : (idemCounterB freeIdemX freeIdemY).mapVal h = idemCounterB s t := by
    rw [mapVal_idemCounterB h h.map_zero, hx, hy]
  rw [← hA, ← hB, Interp.elemEquivFin_def]
  intro φ; rw [← Interp.evalFin_comp, ← Interp.evalFin_comp,
    (Interp.elemEquivFin_def _ _ _ _).mp idemCounter_freeIdem2_elemEquivFin φ]

/-- Infinitary version of `idemCounter_elemEquivFin` for `1`-idempotent infinitary semirings. -/
theorem idemCounter_elemEquiv {S : Type s} [InfinitarySemiring S] (hidem : IsInfNIdempotent S 1)
    (s t : S) : Interp.ElemEquiv (idemCounterA s t) Fin.elim0 (idemCounterB s t) Fin.elim0 := by
  rw [Interp.elemEquiv_def]; intro φ; rw [Interp.eval_eq_evalFin, Interp.eval_eq_evalFin]
  exact (Interp.elemEquivFin_def _ _ _ _).mp
    (idemCounter_elemEquivFin (isFinNIdempotent_one_iff_isFullyIdempotent.mp
      hidem.isFinNIdempotent) s t) φ

private lemma not_finCompletes_idem_of_ne {S : Type s} [CommSemiring S]
    (hidem : IsFullyIdempotent S) {s t : S} (hs : s ≠ 0) (ht : t ≠ 0) (hne : s ≠ t) :
    (∀ {m : ℕ}, 1 ≤ m → ¬ GmCompleteFin S m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmCompleteFin S n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → ¬ BGmCompleteFin S m) ∧ ¬ GCompleteFin S := by
  have h := not_finCompletes_of_rank (idemCounterA s t) (idemCounterB s t)
    (idemCounterA_isModelDefining hs ht) (idemCounterB_isModelDefining hs ht)
    (not_efWin_one_idemCounter s t hs ht hne)
  have he := idemCounter_elemEquivFin hidem s t
  have hr {m : ℕ} : Interp.RankEquivFin m (idemCounterA s t) Fin.elim0
      (idemCounterB s t) Fin.elim0 :=
    (Interp.rankEquivFin_def _ _ _ _ _).mpr fun φ _ ↦ (Interp.elemEquivFin_def _ _ _ _).mp he φ
  exact ⟨fun hm ↦ h.1 hm hr, fun hn hm ↦ h.2.1 hn hm hr, fun hm ↦ h.2.2.1 hm hr, h.2.2.2 he⟩

private noncomputable def ringEquivBoolOfTwoVal {S : Type s} [CommSemiring S] [Nontrivial S]
    (h11 : (1 : S) + 1 = 1) (h01 : ∀ x : S, x = 0 ∨ x = 1) : S ≃+* BoolSemiring := by
  classical
  refine
    { toFun := fun x ↦ if x = 0 then 0 else 1
      invFun := fun b ↦ if b.val then 1 else 0
      left_inv := fun x ↦ by rcases h01 x with rfl | rfl <;> simp
      right_inv := fun b ↦ by rcases b with ⟨_ | _⟩ <;> [ext; ext] <;> simp
      map_mul' := fun x y ↦ by
        rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;> simp
      map_add' := fun x y ↦ by
        rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl
        · simp
        · simp
        · simp
        · rw [h11]; simp only [one_ne_zero, ↓reduceIte]; ext; simp }

/-- **Theorem (`thm-complIdem`, finitary single-rank version)**: if `G_1` is sound and `G_m` is
complete for some `m ≥ 1` on `S`, then `S ≃+* BoolSemiring` (`L934–937`). -/
theorem thm_complIdem_fin_of_one_le {S : Type s} [CommSemiring S] [Nontrivial S] {m : ℕ}
    (hm : 1 ≤ m) (hs : GmSoundFin S 1) (hc : GmCompleteFin S m) :
    Nonempty (S ≃+* BoolSemiring) := by
  have hidem := gmSoundFin_one_iff_isFullyIdempotent.mp hs
  have h11 : (1 : S) + 1 = 1 := (isAddIdempotent_iff.mp (isFullyIdempotent_iff.mp hidem).1) 1
  have h01 : ∀ x : S, x = 0 ∨ x = 1 := fun x ↦ by
    by_contra hx; push Not at hx
    exact (not_finCompletes_idem_of_ne hidem hx.1 one_ne_zero hx.2).1 hm hc
  exact ⟨ringEquivBoolOfTwoVal h11 h01⟩

/-- **Theorem (`thm-complIdem`, finitary)**: if for all `m : ℕ`, `G_m` is sound and complete for
`≡_m` on `S`, then `S ≃+* BoolSemiring` (`L934–937`). -/
theorem thm_complIdem_fin {S : Type s} [CommSemiring S] [Nontrivial S]
    (h : ∀ m : ℕ, GmSoundFin S m ∧ GmCompleteFin S m) : Nonempty (S ≃+* BoolSemiring) :=
  thm_complIdem_fin_of_one_le le_rfl (h 1).1 (h 1).2

/-- **Theorem (`thm-complIdem`, infinitary)**: if for all `m : ℕ`, `G_m` is sound and complete for
`≡_m` on an infinitary semiring `S`, then `InfinitaryEquiv S BoolSemiring` (`L934–937`). -/
theorem thm_complIdem {S : Type s} [InfinitarySemiring S]
    (h : ∀ m : ℕ, GmSound S m ∧ GmComplete S m) : Nonempty (InfinitaryEquiv S BoolSemiring) := by
  classical
  have hidem1 : IsInfNIdempotent S 1 := gmSound_one_iff_isInfNIdempotent_one.mp (h 1).1
  have hidem : IsFullyIdempotent S :=
    isFinNIdempotent_one_iff_isFullyIdempotent.mp hidem1.isFinNIdempotent
  have hfin : GmCompleteFin S 1 := fun L _ _ A B _ _ _ _ πA πB hA hB hr ↦
    (h 1).2 πA πB hA hB ((Interp.rankEquiv_eq_rankEquivFin 1 πA Fin.elim0 πB Fin.elim0).mpr hr)
  have h11 : (1 : S) + 1 = 1 := (isAddIdempotent_iff.mp (isFullyIdempotent_iff.mp hidem).1) 1
  have h01 : ∀ x : S, x = 0 ∨ x = 1 := fun x ↦ by
    by_contra hx; push Not at hx
    exact (not_finCompletes_idem_of_ne hidem hx.1 one_ne_zero hx.2).1 le_rfl hfin
  let e := ringEquivBoolOfTwoVal h11 h01
  refine ⟨⟨e, fun {ι} f ↦ ?_, fun {ι} f ↦ ?_⟩⟩
  · by_cases hex : ∃ i : ι, f i = 1
    · obtain ⟨i₀, hi₀⟩ := hex
      have hgf : ∀ i, (if i = i₀ then (1 : S) else 0) ≤ f i := fun i ↦ by
        split_ifs with h'; exacts [h' ▸ hi₀ ▸ le_rfl, zero_le]
      let esum : Unit ⊕ {i : ι // i ≠ i₀} ≃ ι :=
        ⟨Sum.elim (fun _ ↦ i₀) Subtype.val, fun i ↦ if h' : i = i₀ then .inl () else .inr ⟨i, h'⟩,
          fun x ↦ by cases x with | inl u => simp | inr v => simp [v.2],
          fun i ↦ by by_cases h' : i = i₀ <;> simp [h']⟩
      have hsum1 : isum (fun i : ι ↦ if i = i₀ then (1 : S) else 0) = 1 := by
        rw [← isum_comp_equiv esum,
          show (fun i : ι ↦ if i = i₀ then (1 : S) else 0) ∘ esum =
            Sum.elim (fun _ : Unit ↦ (1 : S)) (fun _ : {i : ι // i ≠ i₀} ↦ 0) from funext fun x ↦
              by cases x with | inl _ => simp [esum] | inr v => simp [esum, v.2],
          isum_sumElim, isum_fintype, isum_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_unit, one_smul, add_zero]
      have hle : (1 : S) ≤ isum f := hsum1 ▸ isum_mono hgf
      have hisum1 : isum f = 1 := (h01 (isum f)).resolve_left fun hz ↦
        one_ne_zero (le_antisymm (hz ▸ hle) zero_le)
      rw [hisum1, map_one, isum_latticeSemiring]; ext
      rw [show (1 : BoolSemiring).val = (⊤ : Bool) from rfl]
      refine le_antisymm (le_trans ?_ (le_iSup (fun j ↦ (e (f j)).val) i₀)) le_top
      rw [hi₀, map_one]; rfl
    · have hf0 : f = fun _ ↦ 0 := funext fun i ↦ (h01 (f i)).resolve_right fun h1 ↦ hex ⟨i, h1⟩
      subst hf0; rw [isum_zero, map_zero,
        show e ∘ (fun _ : ι ↦ (0 : S)) = fun _ ↦ (0 : BoolSemiring) from funext fun _ ↦ map_zero e,
        isum_zero]
  · by_cases hex : ∃ i : ι, f i = 0
    · obtain ⟨i₀, hi₀⟩ := hex
      rw [iprod_eq_zero_of_exists_zero ⟨i₀, hi₀⟩, map_zero]
      exact (iprod_eq_zero_of_exists_zero ⟨i₀, by simp [hi₀]⟩).symm
    · have hf1 : f = fun _ ↦ 1 := funext fun i ↦ (h01 (f i)).resolve_left fun h0 ↦ hex ⟨i, h0⟩
      subst hf1
      have hp1 : iprod (fun _ : ι ↦ (1 : S)) = 1 := by
        rcases isEmpty_or_nonempty ι with hemp | hne
        · rw [← iprod_comp_equiv (Equiv.equivOfIsEmpty Empty ι), iprod_fintype]; simp
        · have hcard : (1 : ℕ∞) ≤ ENat.card ι := Order.one_le_iff_ne_zero.mpr
            ((ENat.card_eq_zero_iff_empty ι).not.mpr (not_isEmpty_iff.mpr hne))
          simpa using hidem1.iprod_const_eq (1 : S) hcard (by simp : (1 : ℕ∞) ≤ ENat.card Unit)
      rw [hp1, map_one,
        show e ∘ (fun _ : ι ↦ (1 : S)) = fun _ ↦ (1 : BoolSemiring) from funext fun _ ↦ map_one e,
        iprod_latticeSemiring]
      exact LatticeSemiring.ext (by rw [LatticeSemiring.one_val, iInf_top])

/-- Any nontrivial fully idempotent semiring not isomorphic to `BoolSemiring` fails completeness
of `G_m`, `CG_m^n`, `BG_m`, and `G` on finite interpretations (`L929–937`). -/
theorem not_finCompletes_of_isFullyIdempotent_not_iso_bool {S : Type s} [CommSemiring S]
    [Nontrivial S] (hidem : IsFullyIdempotent S) (hno : ¬ Nonempty (S ≃+* BoolSemiring)) :
    (∀ {m : ℕ}, 1 ≤ m → ¬ GmCompleteFin S m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmCompleteFin S n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → ¬ BGmCompleteFin S m) ∧ ¬ GCompleteFin S := by
  classical
  have h11 : (1 : S) + 1 = 1 := (isAddIdempotent_iff.mp (isFullyIdempotent_iff.mp hidem).1) 1
  have hex : ∃ s : S, s ≠ 0 ∧ s ≠ 1 := by
    by_contra hall; push Not at hall
    exact hno ⟨ringEquivBoolOfTwoVal h11 fun x ↦
      if hx : x = 0 then Or.inl hx else Or.inr (hall x hx)⟩
  obtain ⟨s, hs0, hs1⟩ := hex
  exact not_finCompletes_idem_of_ne hidem hs0 one_ne_zero hs1

/-- Any `1`-idempotent infinitary semiring not isomorphic to `BoolSemiring` fails completeness
of `G_m`, `CG_m^n`, `BG_m`, and `G` (`L929–937`). -/
theorem not_infCompletes_of_isInfNIdempotent_not_iso_bool {S : Type s} [InfinitarySemiring S]
    (hidem : IsInfNIdempotent S 1) (hno : ¬ Nonempty (S ≃+* BoolSemiring)) :
    (∀ {m : ℕ}, 1 ≤ m → ¬ GmComplete S m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmComplete S n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → ¬ BGmComplete S m) ∧ ¬ GComplete S := by
  classical
  have hfid : IsFullyIdempotent S :=
    isFinNIdempotent_one_iff_isFullyIdempotent.mp hidem.isFinNIdempotent
  have h11 : (1 : S) + 1 = 1 := (isAddIdempotent_iff.mp (isFullyIdempotent_iff.mp hfid).1) 1
  have hex : ∃ s : S, s ≠ 0 ∧ s ≠ 1 := by
    by_contra hall; push Not at hall
    exact hno ⟨ringEquivBoolOfTwoVal h11 fun x ↦
      if hx : x = 0 then Or.inl hx else Or.inr (hall x hx)⟩
  obtain ⟨s, hs0, hs1⟩ := hex
  have h := not_infCompletes_of_rank (idemCounterA s (1 : S)) (idemCounterB s (1 : S))
    (idemCounterA_isModelDefining hs0 one_ne_zero) (idemCounterB_isModelDefining hs0 one_ne_zero)
    (not_efWin_one_idemCounter s 1 hs0 one_ne_zero hs1)
  have he := idemCounter_elemEquivFin hfid s 1
  have hr {m : ℕ} : Interp.RankEquivFin m (idemCounterA s (1 : S)) Fin.elim0
      (idemCounterB s (1 : S)) Fin.elim0 :=
    (Interp.rankEquivFin_def _ _ _ _ _).mpr fun φ _ ↦ (Interp.elemEquivFin_def _ _ _ _).mp he φ
  exact ⟨fun hm ↦ h.1 hm hr, fun hn hm ↦ h.2.1 hn hm hr, fun hm ↦ h.2.2.1 hm hr, h.2.2.2 he⟩

end IdemCounter

/-! ### Completeness failures on `PosBool[X]` and `𝕎[X]` (Figure 1) -/

section CompletenessPosBoolWhy

private lemma isInfNIdempotent_one_posBoolSemiring (X : Type u) :
    IsInfNIdempotent (PosBoolSemiring X) 1 := by
  rw [isInfNIdempotent_def]; intro a k l hk hl
  have hne {m : ℕ∞} (hm : (1 : ℕ∞) ≤ m) : m ≠ 0 := by rintro rfl; simp at hm
  have hcm_self (m : ℕ∞) : constMult a m a = m := by rw [constMult_def]; simp
  have hcm_ne (m : ℕ∞) {x : PosBoolSemiring X} (hx : x ≠ a) : constMult a m x = 0 := by
    rw [constMult_def]; simp [hx]
  have hfst (m : ℕ∞) : (fun _ : MultCarrier (constMult a m) ↦ a) = Sigma.fst := by
    funext ⟨x, _, hx⟩; symm; by_contra hxa
    rw [hcm_ne m hxa] at hx
    exact not_lt_zero hx
  have hs (m : ℕ∞) (hm : m ≠ 0) : InfinitarySemiring.msum (constMult a m) = a := by
    have heq : InfinitarySemiring.msum (constMult a m) =
        isum fun _ : MultCarrier (constMult a m) ↦ a := by
      rw [isum_def, hfst, fiberMult_multCarrier_fst]
    rw [heq]; apply PosBoolSemiring.ext; ext s; rw [mem_isum_posBoolSemiring]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨a, 0, ?_⟩, h⟩⟩
    rw [hcm_self]; exact pos_iff_ne_zero.mpr hm
  have hp (m : ℕ∞) (hm : m ≠ 0) : InfinitarySemiring.mprod (constMult a m) = a := by
    have heq : InfinitarySemiring.mprod (constMult a m) =
        iprod fun _ : MultCarrier (constMult a m) ↦ a := by
      rw [iprod_def, hfst, fiberMult_multCarrier_fst]
    rw [heq]; apply PosBoolSemiring.ext; ext s; rw [mem_iprod_posBoolSemiring]
    refine ⟨fun h ↦ h ⟨a, 0, ?_⟩, fun h _ ↦ h⟩
    rw [hcm_self]; exact pos_iff_ne_zero.mpr hm
  exact ⟨(hs k (hne hk)).trans (hs l (hne hl)).symm, (hp k (hne hk)).trans (hp l (hne hl)).symm⟩

private lemma not_nonempty_ringEquiv_posBool_bool {X : Type u} [Nonempty X] :
    ¬ Nonempty (PosBoolSemiring X ≃+* BoolSemiring) := fun ⟨e⟩ ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases eq_zero_or_eq_one_of_ringEquiv_boolSemiring e (PosBoolSemiring.var x₀) with h0 | h1
  · have hm : ({x₀} : Finset X) ∈ (PosBoolSemiring.var x₀).carrier := by simp
    rw [h0] at hm; exact PosBoolSemiring.notMem_zero _ hm
  · have hm : (∅ : Finset X) ∈ (1 : PosBoolSemiring X).carrier := PosBoolSemiring.mem_one ∅
    rw [← h1] at hm; simp at hm

theorem posBoolSemiring_fin_completeness_failures (X : Type u) [Nonempty X] :
    (∀ {m : ℕ}, 1 ≤ m → ¬ GmCompleteFin (PosBoolSemiring X) m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmCompleteFin (PosBoolSemiring X) n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → ¬ BGmCompleteFin (PosBoolSemiring X) m) ∧
    ¬ GCompleteFin (PosBoolSemiring X) :=
  not_finCompletes_of_isFullyIdempotent_not_iso_bool
    (isLatticeSemiring_iff.mp (isLatticeSemiring_posBoolSemiring X)).1
    not_nonempty_ringEquiv_posBool_bool

theorem posBoolSemiring_completeness_failures (X : Type u) [Nonempty X] :
    (∀ {m : ℕ}, 1 ≤ m → ¬ GmComplete (PosBoolSemiring X) m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmComplete (PosBoolSemiring X) n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → ¬ BGmComplete (PosBoolSemiring X) m) ∧
    ¬ GComplete (PosBoolSemiring X) :=
  not_infCompletes_of_isInfNIdempotent_not_iso_bool
    (isInfNIdempotent_one_posBoolSemiring X)
    not_nonempty_ringEquiv_posBool_bool

private lemma isFullyIdempotent_whySemiring_unit : IsFullyIdempotent (WhySemiring Unit) := by
  rw [isFullyIdempotent_iff, isMulIdempotent_iff]
  refine ⟨isAddIdempotent_whySemiring Unit, fun a ↦ WhySemiring.ext (by
    ext s; simp only [WhySemiring.mem_mul_union]
    refine ⟨fun ⟨u, hu, v, hv, hs⟩ ↦ ?_, fun hs ↦ ⟨s, hs, s, hs, (Finset.union_self s).symm⟩⟩
    have hun (t : Finset Unit) : t = ∅ ∨ t = {()} :=
      if h : () ∈ t then Or.inr (by ext x; cases x; simp [h])
      else Or.inl (by ext x; cases x; simp [h])
    rcases hun u with rfl | rfl
    · simpa [hs] using hv
    · rcases hun v with rfl | rfl <;> simpa [hs] using hu)⟩

private noncomputable def whyUnitMap {X : Type u} (x₀ : X) :
    WhySemiring Unit →+* WhySemiring X where
  toFun p := by classical exact ⟨(Finset.image fun _ : Unit ↦ x₀) '' p.sets⟩
  map_zero' := WhySemiring.ext (Set.image_empty _)
  map_one' := WhySemiring.ext (by
    classical
    ext s; simp only [Set.mem_image, WhySemiring.mem_one, exists_eq_left, Finset.image_empty,
      eq_comm])
  map_mul' p q := WhySemiring.ext (by
    classical
    ext s; simp only [Set.mem_image, WhySemiring.mem_mul_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨Finset.image (fun _ ↦ x₀) a, ⟨a, ha, rfl⟩,
        Finset.image (fun _ ↦ x₀) b, ⟨b, hb, rfl⟩, by rw [Finset.image_union]⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a ∪ b, ⟨a, ha, b, hb, rfl⟩, by rw [Finset.image_union]⟩)
  map_add' p q := WhySemiring.ext (Set.image_union _ p.sets q.sets)

private lemma whySemiring_idemCounter_setup {X : Type u} (x₀ : X) :
    (WhySemiring.var x₀ ≠ 0 ∧ WhySemiring.var x₀ ≠ 1) ∧
    Interp.ElemEquivFin (idemCounterA (WhySemiring.var x₀) 1) Fin.elim0
      (idemCounterB (WhySemiring.var x₀) 1) Fin.elim0 := by
  classical
  let f := whyUnitMap x₀
  have hvar : f (WhySemiring.var ()) = WhySemiring.var x₀ := WhySemiring.ext (by
    ext s; simp only [f, whyUnitMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Set.mem_image, WhySemiring.mem_var]
    exact ⟨fun ⟨_, ht, hs⟩ ↦ by
        rcases ht with rfl; exact hs.symm.trans (Finset.image_singleton _ ()),
      fun hs ↦ ⟨{()}, rfl, hs ▸ Finset.image_singleton (fun _ : Unit ↦ x₀) ()⟩⟩)
  refine ⟨⟨fun h ↦ WhySemiring.notMem_zero {x₀} (h ▸ (WhySemiring.mem_var x₀ {x₀}).mpr rfl),
      fun h ↦ ?_⟩, ?_⟩
  · have hm : (∅ : Finset X) ∈ (1 : WhySemiring X).sets := (WhySemiring.mem_one _).mpr rfl
    rw [← h] at hm; simp at hm
  · rw [← hvar, ← f.map_one, ← mapVal_idemCounterA f f.map_zero (WhySemiring.var ()) 1,
      ← mapVal_idemCounterB f f.map_zero (WhySemiring.var ()) 1, Interp.elemEquivFin_def]
    intro φ; rw [← Interp.evalFin_comp, ← Interp.evalFin_comp]
    exact congrArg f ((Interp.elemEquivFin_def _ _ _ _).mp
      (idemCounter_elemEquivFin isFullyIdempotent_whySemiring_unit (WhySemiring.var ()) 1) φ)

theorem whySemiring_fin_completeness_failures (X : Type u) [Nonempty X] :
    (∀ {m : ℕ}, 1 ≤ m → ¬ GmCompleteFin (WhySemiring X) m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmCompleteFin (WhySemiring X) n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → ¬ BGmCompleteFin (WhySemiring X) m) ∧
    ¬ GCompleteFin (WhySemiring X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨⟨h0, h1⟩, he⟩ := whySemiring_idemCounter_setup x₀
  have h := not_finCompletes_of_rank (idemCounterA (WhySemiring.var x₀) 1)
    (idemCounterB (WhySemiring.var x₀) 1)
    (idemCounterA_isModelDefining h0 one_ne_zero) (idemCounterB_isModelDefining h0 one_ne_zero)
    (not_efWin_one_idemCounter (WhySemiring.var x₀) 1 h0 one_ne_zero h1)
  have hr {m : ℕ} : Interp.RankEquivFin m (idemCounterA (WhySemiring.var x₀) 1) Fin.elim0
      (idemCounterB (WhySemiring.var x₀) 1) Fin.elim0 :=
    (Interp.rankEquivFin_def _ _ _ _ _).mpr fun φ _ ↦ (Interp.elemEquivFin_def _ _ _ _).mp he φ
  exact ⟨fun hm ↦ h.1 hm hr, fun hn hm ↦ h.2.1 hn hm hr, fun hm ↦ h.2.2.1 hm hr, h.2.2.2 he⟩

theorem whySemiring_completeness_failures (X : Type u) [Fintype X] [Nonempty X] :
    (∀ {m : ℕ}, 1 ≤ m → ¬ GmComplete (WhySemiring X) m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmComplete (WhySemiring X) n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → ¬ BGmComplete (WhySemiring X) m) ∧
    ¬ GComplete (WhySemiring X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨⟨h0, h1⟩, he⟩ := whySemiring_idemCounter_setup x₀
  have h := not_infCompletes_of_rank (idemCounterA (WhySemiring.var x₀) 1)
    (idemCounterB (WhySemiring.var x₀) 1)
    (idemCounterA_isModelDefining h0 one_ne_zero) (idemCounterB_isModelDefining h0 one_ne_zero)
    (not_efWin_one_idemCounter (WhySemiring.var x₀) 1 h0 one_ne_zero h1)
  have hr {m : ℕ} : Interp.RankEquivFin m (idemCounterA (WhySemiring.var x₀) 1) Fin.elim0
      (idemCounterB (WhySemiring.var x₀) 1) Fin.elim0 :=
    (Interp.rankEquivFin_def _ _ _ _ _).mpr fun φ _ ↦ (Interp.elemEquivFin_def _ _ _ _).mp he φ
  exact ⟨fun hm ↦ h.1 hm hr, fun hn hm ↦ h.2.1 hn hm hr, fun hm ↦ h.2.2.1 hm hr, h.2.2.2 he⟩

end CompletenessPosBoolWhy

end Papers.arxiv_2308_04910
