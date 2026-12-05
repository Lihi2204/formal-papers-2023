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

public import Papers.arxiv_2308_04910.CompletenessFinite
public import Papers.arxiv_2308_04910.ElementaryCounterexamples
public import Papers.arxiv_2308_04910.Games
public import Papers.arxiv_2308_04910.ProvenanceSemirings
public import Papers.arxiv_2308_04910.Semirings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.2 `prop-V1equiv` and Figure 1 Completeness & Soundness Counterexamples

Formalization under standard Lean axioms of the remaining completeness and soundness cells of
Figure 1 (`sum-Gm-BGm`, `BrinkeGraedelMrkonjic.tex` L400–550) and Section 3.2 (`prop-V1equiv`,
L939–993) of Brinke, Grädel, and Mrkonjić, *Ehrenfeucht–Fraïssé Games in Semiring Semantics*
(`arXiv:2308.04910v1`):

* `prop_V1equiv`, `propV1_exA`, `propV1_exB`, and rank-1 completeness failures on `TropSemiring`
  (`𝕋`) and `ViterbiSemiring` (`𝕍`);
* Finite and infinitary completeness failures on `DoubtSemiring` (`𝔻`) and `LukasiewiczSemiring`
  (`𝕃`);
* Finite completeness failures on `BoolPolySemiring X` (`𝔹[X]`, `[Nonempty X]`);
* Finite and infinitary completeness failures on `SorbSemiring X` (`𝕊[X]`) and
  `SorbInfSemiring X` (`𝕊^∞[X]`) under `[Nontrivial X]`, plus rank-1 failures under `[Nonempty X]`;
* Remaining Figure 1 soundness failures (`¬ GmSoundFin`, `¬ CGmSoundFin`, `¬ GmSound`,
  `¬ CGmSound`), sharp `WhySemiring` threshold soundness/failure, and finite `G`-soundness.
-/

public section
namespace Papers.arxiv_2308_04910
open FirstOrder
open scoped ENNReal
universe u v w w' s t

/-! ### Shared private helpers -/

section SharedHelpers

private lemma instLiteral_map_unary_snoc' {L : Language.{u, v}} {B : Type w'}
    (r : L.Relations 1) (p : Bool) (args : Fin 1 → Fin 1) (x : B) :
    (⟨1, r, p, args⟩ : InstLiteral L (Fin 1)).map (Fin.snoc (α := fun _ ↦ B) Fin.elim0 x) =
      ⟨1, r, p, fun _ ↦ x⟩ := by
  have h : Fin.snoc (α := fun _ ↦ B) Fin.elim0 x ∘ args = fun _ ↦ x := funext fun i ↦ by
    rw [Function.comp_apply, Fin.eq_zero (args i), show (0 : Fin 1) = Fin.last 0 from rfl,
      Fin.snoc_last]
  change (⟨1, r, p, Fin.snoc (α := fun _ ↦ B) Fin.elim0 x ∘ args⟩ : InstLiteral L B) = _; rw [h]

private lemma equiv_comp_snoc' {X : Type w'} {Y : Type w} (e : X ≃ Y) {n : ℕ}
    (f : Fin n → X) (z : X) : (⇑e ∘ Fin.snoc f z) = Fin.snoc (⇑e ∘ f) (e z) :=
  funext (Fin.lastCases (by simp) (fun _ ↦ by simp))

private noncomputable def monPosInterp' {A : Type w} {S : Type s} [Zero S] (rVal : A → S) :
    Interp monadicLang A S where
  val l := match l.arity, l.rel, l.args with | 1, (), args => if l.pos then rVal (args 0) else 0

@[simp] private lemma monPosInterp'_true {A : Type w} {S : Type s} [Zero S] (rVal : A → S)
    (args : Fin 1 → A) : monPosInterp' rVal ⟨1, (), true, args⟩ = rVal (args 0) := rfl
@[simp] private lemma monPosInterp'_false {A : Type w} {S : Type s} [Zero S] (rVal : A → S)
    (args : Fin 1 → A) : monPosInterp' rVal ⟨1, (), false, args⟩ = 0 := rfl

private lemma monPosInterp'_isModelDefining {A : Type w} {S : Type s} [Zero S] {rVal : A → S}
    (h : ∀ x : A, rVal x ≠ 0) : (monPosInterp' rVal).IsModelDefining :=
  Interp.isModelDefining_iff.mpr fun ⟨arity, rel, pos, args⟩ ↦ match arity, rel with
    | 1, () => by
      have hn : (⟨1, (), pos, args⟩ : InstLiteral monadicLang A).neg = ⟨1, (), !pos, args⟩ := rfl
      rw [hn]; cases pos <;> simp [h (args 0)]

private lemma not_efWin_one_monadic' {A : Type w} {B : Type w'} {S : Type s}
    (πA : Interp monadicLang A S) (πB : Interp monadicLang B S) (x₀ : A)
    (hdiff : ∀ y : B, πA ⟨1, (), true, fun _ ↦ x₀⟩ ≠ πB ⟨1, (), true, fun _ ↦ y⟩) :
    ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0 := fun hwin ↦ by
  obtain ⟨y, hy⟩ := ((efWin_succ 0 πA Fin.elim0 πB Fin.elim0).mp hwin).2.1 x₀
  have hl := (Interp.localIso_iff.mp ((efWin_zero _ _ _ _).mp hy)).2 ⟨1, (), true, fun _ ↦ 0⟩
  rw [instLiteral_map_unary_snoc' (L := monadicLang) () true _ x₀,
    instLiteral_map_unary_snoc' (L := monadicLang) () true _ y] at hl
  exact hdiff y hl

private def comapInterp' {L : Language.{u, v}} {A : Type w} {A' : Type w'} {S : Type s}
    (e : A' → A) (π : Interp L A S) : Interp L A' S := ⟨fun l ↦ π (l.map e)⟩

private lemma efWin_comap_equiv' {L : Language.{u, v}} {A : Type w} {A' : Type w'}
    {B : Type w} {B' : Type w'} {S : Type s} (eA : A' ≃ A) (eB : B' ≃ B)
    (πA : Interp L A S) (πB : Interp L B S) :
    ∀ {m k : ℕ} {a : Fin k → A'} {b : Fin k → B'},
      EFWin m (comapInterp' eA πA) a (comapInterp' eB πB) b → EFWin m πA (eA ∘ a) πB (eB ∘ b)
  | 0, _, _, _, h => by
    rw [efWin_zero] at h ⊢; obtain ⟨heq, hlit⟩ := Interp.localIso_iff.mp h
    exact Interp.localIso_iff.mpr ⟨fun i j ↦ by
        simpa only [Function.comp_apply, eA.injective.eq_iff, eB.injective.eq_iff] using heq i j,
      fun l ↦ by simpa [comapInterp', InstLiteral.map_comp] using hlit l⟩
  | m + 1, _, _, _, h => by
    rw [efWin_succ] at h ⊢
    refine ⟨(efWin_zero _ _ _ _).mp
        (efWin_comap_equiv' eA eB πA πB (m := 0) ((efWin_zero _ _ _ _).mpr h.1)),
      fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y', hy'⟩ := h.2.1 (eA.symm x); refine ⟨eB y', ?_⟩
      have hr := efWin_comap_equiv' eA eB πA πB hy'
      rwa [equiv_comp_snoc' eA, eA.apply_symm_apply, equiv_comp_snoc' eB] at hr
    · obtain ⟨x', hx'⟩ := h.2.2 (eB.symm y); refine ⟨eA x', ?_⟩
      have hr := efWin_comap_equiv' eA eB πA πB hx'
      rwa [equiv_comp_snoc' eA, equiv_comp_snoc' eB, eB.apply_symm_apply] at hr

private lemma ulift_rank_setup' {L : Language.{0, 0}} {A B : Type} [Fintype A] [Fintype B]
    {S : Type s} [CommSemiring S] (πA : Interp L A S) (πB : Interp L B S)
    (hA : πA.IsModelDefining) (hB : πB.IsModelDefining)
    (hnowin : ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0) :
    let πA' := comapInterp' (Equiv.ulift : ULift.{s} A ≃ A) πA
    let πB' := comapInterp' (Equiv.ulift : ULift.{s} B ≃ B) πB
    πA'.IsModelDefining ∧ πB'.IsModelDefining ∧
    (∀ m : ℕ, 1 ≤ m → ¬ EFWin m πA' Fin.elim0 πB' Fin.elim0) ∧
    (∀ {m : ℕ}, Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 →
      Interp.RankEquivFin m πA' Fin.elim0 πB' Fin.elim0) := by
  have he0 {X : Type} (e : ULift.{s} X ≃ X) :
      (e ∘ (Fin.elim0 : Fin 0 → ULift.{s} X)) = Fin.elim0 := funext fun i ↦ i.elim0
  refine ⟨Interp.isModelDefining_iff.mpr fun l ↦ (Interp.isModelDefining_iff.mp hA) (l.map _),
    Interp.isModelDefining_iff.mpr fun l ↦ (Interp.isModelDefining_iff.mp hB) (l.map _),
    fun m hm hw ↦ ?_, fun hr ↦ ?_⟩
  · have hw1 := efWin_comap_equiv' Equiv.ulift Equiv.ulift πA πB (hw.mono hm)
    rw [he0, he0] at hw1; exact hnowin hw1
  · rw [Interp.rankEquivFin_def] at hr ⊢; intro φ hqr
    have iA : Interp.Iso (comapInterp' (Equiv.ulift : ULift.{s} A ≃ A) πA) πA :=
      ⟨Equiv.ulift, fun _ ↦ rfl⟩
    have iB : Interp.Iso (comapInterp' (Equiv.ulift : ULift.{s} B ≃ B) πB) πB :=
      ⟨Equiv.ulift, fun _ ↦ rfl⟩
    rw [iA.evalFin_eq, iB.evalFin_eq, he0, he0]; exact hr φ hqr

private lemma not_finCompletes_of_rank' {L : Language.{0, 0}} [L.IsRelational]
    [Finite (Σ k, L.Relations k)] {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {S : Type s} [CommSemiring S] (πA : Interp L A S) (πB : Interp L B S)
    (hA : πA.IsModelDefining) (hB : πB.IsModelDefining)
    (hnowin : ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0) :
    (∀ {m : ℕ}, 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 → ¬ GmCompleteFin S m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 →
      ¬ CGmCompleteFin S n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 →
      ¬ BGmCompleteFin S m) ∧
    (Interp.ElemEquivFin πA Fin.elim0 πB Fin.elim0 → ¬ GCompleteFin S) := by
  obtain ⟨hA', hB', hnw', hreq'⟩ := ulift_rank_setup' πA πB hA hB hnowin
  refine ⟨fun hm hr hc ↦ hnw' _ hm (hc _ _ hA' hB' (hreq' hr)),
    fun hn hm hr hc ↦ hnw' _ hm ((hc _ _ hA' hB' (hreq' hr)).efWin hn),
    fun hm hr hc ↦ hnw' _ hm (hc _ _ hA' hB' (hreq' hr)).efWin,
    fun he hc ↦ hnw' 1 le_rfl ((efUnrestrictedWin_iff.mp (hc _ _ hA' hB'
      ((Interp.elemEquivFin_def _ _ _ _).mpr fun φ ↦
        (Interp.rankEquivFin_def _ _ _ _ _).mp (hreq' ((Interp.rankEquivFin_def _ _ _ _ _).mpr
          fun ψ _ ↦ (Interp.elemEquivFin_def _ _ _ _).mp he ψ)) φ le_rfl))) 1)⟩

private lemma not_infCompletes_of_rank' {L : Language.{0, 0}} [L.IsRelational]
    [Finite (Σ k, L.Relations k)] {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {S : Type s} [InfinitarySemiring S] (πA : Interp L A S) (πB : Interp L B S)
    (hA : πA.IsModelDefining) (hB : πB.IsModelDefining)
    (hnowin : ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0) :
    (∀ {m : ℕ}, 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 → ¬ GmComplete S m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 →
      ¬ CGmComplete S n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0 → ¬ BGmComplete S m) ∧
    (Interp.ElemEquivFin πA Fin.elim0 πB Fin.elim0 → ¬ GComplete S) := by
  obtain ⟨hA', hB', hnw', hreq'⟩ := ulift_rank_setup' πA πB hA hB hnowin
  have hri {m : ℕ} (hr : Interp.RankEquivFin m πA Fin.elim0 πB Fin.elim0) :=
    (Interp.rankEquiv_eq_rankEquivFin m _ Fin.elim0 _ Fin.elim0).mpr (hreq' hr)
  refine ⟨fun hm hr hc ↦ hnw' _ hm (hc _ _ hA' hB' (hri hr)),
    fun hn hm hr hc ↦ hnw' _ hm ((hc _ _ hA' hB' (hri hr)).efWin hn),
    fun hm hr hc ↦ hnw' _ hm (hc _ _ hA' hB' (hri hr)).efWin,
    fun he hc ↦ hnw' 1 le_rfl ((efUnrestrictedWin_iff.mp (hc _ _ hA' hB'
      ((Interp.elemEquiv_def _ _ _ _).mpr fun φ ↦ by
        rw [Interp.eval_eq_evalFin, Interp.eval_eq_evalFin]
        exact (Interp.rankEquivFin_def _ _ _ _ _).mp (hreq'
          ((Interp.rankEquivFin_def _ _ _ _ _).mpr fun ψ _ ↦
            (Interp.elemEquivFin_def _ _ _ _).mp he ψ)) φ le_rfl))) 1)⟩

private lemma mapVal_inj_setup {A B : Type} {S : Type s} {T : Type t} [CommSemiring S]
    [CommSemiring T] (f : S →+* T) (hf : Function.Injective f) (πA : Interp monadicLang A S)
    (πB : Interp monadicLang B S) (hA : πA.IsModelDefining) (hB : πB.IsModelDefining)
    (hnowin : ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0) :
    (πA.mapVal f).IsModelDefining ∧ (πB.mapVal f).IsModelDefining ∧
    ¬ EFWin 1 (πA.mapVal f) Fin.elim0 (πB.mapVal f) Fin.elim0 := by
  have hmd {C : Type} {π : Interp monadicLang C S} (h : π.IsModelDefining) :
      (π.mapVal f).IsModelDefining := Interp.isModelDefining_iff.mpr fun l ↦ by
    simpa [Interp.mapVal_apply, map_eq_zero_iff f hf] using Interp.isModelDefining_iff.mp h l
  have hloc {k : ℕ} {a : Fin k → A} {b : Fin k → B}
      (h : Interp.LocalIso (πA.mapVal f) a (πB.mapVal f) b) : Interp.LocalIso πA a πB b :=
    Interp.localIso_iff.mpr ⟨(Interp.localIso_iff.mp h).1, fun l ↦
      hf (by simpa [Interp.mapVal_apply] using (Interp.localIso_iff.mp h).2 l)⟩
  refine ⟨hmd hA, hmd hB, fun hw ↦ hnowin ?_⟩
  obtain ⟨h0, hf', hb'⟩ := (efWin_succ 0 _ _ _ _).mp hw
  exact (efWin_succ 0 _ _ _ _).mpr ⟨hloc h0,
    fun x ↦ let ⟨y, hy⟩ := hf' x; ⟨y, (efWin_zero ..).mpr (hloc ((efWin_zero ..).mp hy))⟩,
    fun y ↦ let ⟨x, hx⟩ := hb' y; ⟨x, (efWin_zero ..).mpr (hloc ((efWin_zero ..).mp hx))⟩⟩

private lemma not_finCompletes_of_inj_elem {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {S : Type s} {T : Type t} [CommSemiring S] [CommSemiring T]
    (f : S →+* T) (hf : Function.Injective f) (πA : Interp monadicLang A S)
    (πB : Interp monadicLang B S) (hA : πA.IsModelDefining) (hB : πB.IsModelDefining)
    (hnowin : ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0)
    (he : Interp.ElemEquivFin πA Fin.elim0 πB Fin.elim0) :
    (∀ {m : ℕ}, 1 ≤ m → ¬ GmCompleteFin T m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmCompleteFin T n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → ¬ BGmCompleteFin T m) ∧ ¬ GCompleteFin T := by
  obtain ⟨hA', hB', hnw'⟩ := mapVal_inj_setup f hf πA πB hA hB hnowin
  have he' := (Interp.elemEquivFin_def (πA.mapVal f) Fin.elim0 (πB.mapVal f) Fin.elim0).mpr fun φ ↦
    by rw [← Interp.evalFin_comp, ← Interp.evalFin_comp, (Interp.elemEquivFin_def ..).mp he φ]
  have h := not_finCompletes_of_rank' _ _ hA' hB' hnw'
  have hr {m : ℕ} := (Interp.rankEquivFin_def m (πA.mapVal f) Fin.elim0 (πB.mapVal f)
    Fin.elim0).mpr fun φ _ ↦ (Interp.elemEquivFin_def ..).mp he' φ
  exact ⟨fun hm ↦ h.1 hm hr, fun hn hm ↦ h.2.1 hn hm hr, fun hm ↦ h.2.2.1 hm hr, h.2.2.2 he'⟩

private lemma not_bothCompletes_of_inj_elem {A B : Type} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] {S : Type s} {T : Type t} [CommSemiring S] [InfinitarySemiring T]
    (f : S →+* T) (hf : Function.Injective f) (πA : Interp monadicLang A S)
    (πB : Interp monadicLang B S) (hA : πA.IsModelDefining) (hB : πB.IsModelDefining)
    (hnowin : ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0)
    (he : Interp.ElemEquivFin πA Fin.elim0 πB Fin.elim0) :
    ((∀ {m : ℕ}, 1 ≤ m → ¬ GmCompleteFin T m) ∧
     (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmCompleteFin T n m) ∧
     (∀ {m : ℕ}, 1 ≤ m → ¬ BGmCompleteFin T m) ∧ ¬ GCompleteFin T) ∧
    ((∀ {m : ℕ}, 1 ≤ m → ¬ GmComplete T m) ∧
     (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmComplete T n m) ∧
     (∀ {m : ℕ}, 1 ≤ m → ¬ BGmComplete T m) ∧ ¬ GComplete T) := by
  obtain ⟨hA', hB', hnw'⟩ := mapVal_inj_setup f hf πA πB hA hB hnowin
  have he' := (Interp.elemEquivFin_def (πA.mapVal f) Fin.elim0 (πB.mapVal f) Fin.elim0).mpr fun φ ↦
    by rw [← Interp.evalFin_comp, ← Interp.evalFin_comp, (Interp.elemEquivFin_def ..).mp he φ]
  have hr {m : ℕ} := (Interp.rankEquivFin_def m (πA.mapVal f) Fin.elim0 (πB.mapVal f)
    Fin.elim0).mpr fun φ _ ↦ (Interp.elemEquivFin_def ..).mp he' φ
  have h2 := not_infCompletes_of_rank' _ _ hA' hB' hnw'
  exact ⟨not_finCompletes_of_inj_elem f hf πA πB hA hB hnowin he,
    ⟨fun hm ↦ h2.1 hm hr, fun hn hm ↦ h2.2.1 hn hm hr, fun hm ↦ h2.2.2.1 hm hr, h2.2.2.2 he'⟩⟩

private lemma not_rank1_of_inj_hom {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {S : Type s} {T : Type t} [CommSemiring S] [InfinitarySemiring T] (f : S →+* T)
    (hf : Function.Injective f) (πA : Interp monadicLang A S) (πB : Interp monadicLang B S)
    (hA : πA.IsModelDefining) (hB : πB.IsModelDefining)
    (hnowin : ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0)
    (hr : Interp.RankEquivFin 1 πA Fin.elim0 πB Fin.elim0) :
    ¬ GmCompleteFin T 1 ∧ (∀ {n : ℕ}, 1 ≤ n → ¬ CGmCompleteFin T n 1) ∧ ¬ BGmCompleteFin T 1 ∧
    ¬ GmComplete T 1 ∧ (∀ {n : ℕ}, 1 ≤ n → ¬ CGmComplete T n 1) ∧ ¬ BGmComplete T 1 := by
  obtain ⟨hA', hB', hnw'⟩ := mapVal_inj_setup f hf πA πB hA hB hnowin
  have hr' : Interp.RankEquivFin 1 (πA.mapVal f) Fin.elim0 (πB.mapVal f) Fin.elim0 :=
    (Interp.rankEquivFin_def ..).mpr fun φ hqr ↦ by
      rw [← Interp.evalFin_comp, ← Interp.evalFin_comp, (Interp.rankEquivFin_def ..).mp hr φ hqr]
  have hfin := not_finCompletes_of_rank' _ _ hA' hB' hnw'
  have hinf := not_infCompletes_of_rank' _ _ hA' hB' hnw'
  exact ⟨hfin.1 le_rfl hr', fun hn ↦ hfin.2.1 hn le_rfl hr', hfin.2.2.1 le_rfl hr',
    hinf.1 le_rfl hr', fun hn ↦ hinf.2.1 hn le_rfl hr', hinf.2.2.1 le_rfl hr'⟩

private def swap2 : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1

private lemma fin2_elemEquivFin_of_invariant {S : Type s} [CommSemiring S] (a₀ a₁ b₀ b₁ : S)
    (P : S → S → S → S → Prop) (h0 : P 0 0 0 0) (h1 : P 1 1 1 1)
    (hL : P a₀ a₁ b₀ b₁) (hR : P a₁ a₀ b₁ b₀)
    (hadd : ∀ {p₀ p₁ q₀ q₁ p₀' p₁' q₀' q₁'}, P p₀ p₁ q₀ q₁ → P p₀' p₁' q₀' q₁' →
      P (p₀ + p₀') (p₁ + p₁') (q₀ + q₀') (q₁ + q₁'))
    (hmul : ∀ {p₀ p₁ q₀ q₁ p₀' p₁' q₀' q₁'}, P p₀ p₁ q₀ q₁ → P p₀' p₁' q₀' q₁' →
      P (p₀ * p₀') (p₁ * p₁') (q₀ * q₀') (q₁ * q₁'))
    (hdiag : ∀ {p q}, P p p q q → p = q) :
    Interp.ElemEquivFin (monPosInterp' ![a₀, a₁]) Fin.elim0
      (monPosInterp' ![b₀, b₁]) Fin.elim0 := by
  let πA := monPosInterp' ![a₀, a₁]; let πB := monPosInterp' ![b₀, b₁]
  have hs0 : swap2 0 = 1 := Equiv.swap_apply_left 0 1
  have hs1 : swap2 1 = 0 := Equiv.swap_apply_right 0 1
  have hinv : ∀ {k : ℕ} (φ : NNFFormula monadicLang k) (a : Fin k → Fin 2),
      P (πA.evalFin φ a) (πA.evalFin φ (swap2 ∘ a))
        (πB.evalFin φ a) (πB.evalFin φ (swap2 ∘ a)) := by
    intro k φ; induction φ with
    | verum => intro _; simpa using h1
    | falsum => intro _; simpa using h0
    | eq _ _ =>
      intro a; simp only [Interp.evalFin_eq, Function.comp_apply, swap2.injective.eq_iff]
      split_ifs <;> assumption
    | ne _ _ =>
      intro a; simp only [Interp.evalFin_ne, Function.comp_apply, ne_eq, swap2.injective.eq_iff]
      split_ifs <;> assumption
    | lit l =>
      intro a; rcases l with ⟨arity, rel, pos, args⟩; match arity, rel with
      | 1, () =>
        rw [Interp.evalFin_lit, Interp.evalFin_lit, Interp.evalFin_lit, Interp.evalFin_lit]
        cases pos
        · exact h0
        · change P (![a₀, a₁] (a (args 0))) (![a₀, a₁] (swap2 (a (args 0))))
            (![b₀, b₁] (a (args 0))) (![b₀, b₁] (swap2 (a (args 0))))
          generalize a (args 0) = i; fin_cases i
          · simpa [hs0] using hL
          · simpa [hs1] using hR
    | disj _ _ ih₁ ih₂ => intro a; simp only [Interp.evalFin_disj]; exact hadd (ih₁ a) (ih₂ a)
    | conj _ _ ih₁ ih₂ => intro a; simp only [Interp.evalFin_conj]; exact hmul (ih₁ a) (ih₂ a)
    | ex ψ ih =>
      intro a; simp only [Interp.evalFin_ex, Fin.sum_univ_two]
      have h0' := ih (Fin.snoc a 0); have h1' := ih (Fin.snoc a 1)
      rw [equiv_comp_snoc' swap2, hs0] at h0'; rw [equiv_comp_snoc' swap2, hs1] at h1'
      have hs := hadd h0' h1'
      rwa [add_comm (πA.evalFin ψ (Fin.snoc (swap2 ∘ a) 1)),
        add_comm (πB.evalFin ψ (Fin.snoc (swap2 ∘ a) 1))] at hs
    | all ψ ih =>
      intro a; simp only [Interp.evalFin_all, Fin.prod_univ_two]
      have h0' := ih (Fin.snoc a 0); have h1' := ih (Fin.snoc a 1)
      rw [equiv_comp_snoc' swap2, hs0] at h0'; rw [equiv_comp_snoc' swap2, hs1] at h1'
      have hp := hmul h0' h1'
      rwa [mul_comm (πA.evalFin ψ (Fin.snoc (swap2 ∘ a) 1)),
        mul_comm (πB.evalFin ψ (Fin.snoc (swap2 ∘ a) 1))] at hp
  rw [Interp.elemEquivFin_def]; intro φ; have hφ := hinv φ Fin.elim0
  have he : (⇑swap2 ∘ (Fin.elim0 : Fin 0 → Fin 2)) = Fin.elim0 := funext fun i ↦ i.elim0
  rw [he] at hφ; exact hdiag hφ

private def qf1Eval {S : Type s} [CommSemiring S] (x : S) : Option ℕ → S
  | none => 0 | some k => x ^ k
private def qf1Add : Option ℕ → Option ℕ → Option ℕ
  | none, t => t | t, none => t | some a, some b => some (min a b)
private def qf1Mul : Option ℕ → Option ℕ → Option ℕ
  | none, _ => none | _, none => none | some a, some b => some (a + b)
private def qf1Of : NNFFormula monadicLang 1 → Option ℕ
  | .verum | .eq _ _ => some 0
  | .falsum | .ne _ _ | .ex _ | .all _ => none
  | .lit ⟨arity, rel, pos, _⟩ => match arity, rel, pos with
    | 1, (), true => some 1 | 1, (), false => none
  | .disj φ₁ φ₂ => qf1Add (qf1Of φ₁) (qf1Of φ₂)
  | .conj φ₁ φ₂ => qf1Mul (qf1Of φ₁) (qf1Of φ₂)

private lemma qf1_eval_spec {S : Type s} [CommSemiring S] {C : Type w} [Fintype C]
    (π : Interp monadicLang C S) (hneg : ∀ c : C, π ⟨1, (), false, fun _ ↦ c⟩ = 0)
    (hx : ∀ (c : C) (a b : ℕ), π ⟨1, (), true, fun _ ↦ c⟩ ^ a + π ⟨1, (), true, fun _ ↦ c⟩ ^ b =
      π ⟨1, (), true, fun _ ↦ c⟩ ^ min a b) :
    ∀ (ψ : NNFFormula monadicLang 1), ψ.qr = 0 → ∀ c : C,
      π.evalFin ψ (Fin.snoc Fin.elim0 c) = qf1Eval (π ⟨1, (), true, fun _ ↦ c⟩) (qf1Of ψ)
  | .verum, _, _ | .falsum, _, _ => by simp [qf1Of, qf1Eval]
  | .eq i j, _, _ | .ne i j, _, _ => by simp [qf1Of, qf1Eval, Fin.eq_zero i, Fin.eq_zero j]
  | .lit ⟨arity, rel, pos, args⟩, _, c => match arity, rel with
    | 1, () => by
      cases pos
      · rw [Interp.evalFin_lit, instLiteral_map_unary_snoc' (L := monadicLang) () false args c,
          hneg c]; simp [qf1Of, qf1Eval]
      · rw [Interp.evalFin_lit, instLiteral_map_unary_snoc' (L := monadicLang) () true args c]
        simp [qf1Of, qf1Eval]
  | .disj φ₁ φ₂, hqr, c => by
    simp only [NNFFormula.qr_disj, Nat.max_eq_zero_iff] at hqr
    rw [Interp.evalFin_disj, qf1_eval_spec π hneg hx φ₁ hqr.1 c,
      qf1_eval_spec π hneg hx φ₂ hqr.2 c, qf1Of]
    cases qf1Of φ₁ <;> cases qf1Of φ₂ <;> simp [qf1Add, qf1Eval, hx c]
  | .conj φ₁ φ₂, hqr, c => by
    simp only [NNFFormula.qr_conj, Nat.max_eq_zero_iff] at hqr
    rw [Interp.evalFin_conj, qf1_eval_spec π hneg hx φ₁ hqr.1 c,
      qf1_eval_spec π hneg hx φ₂ hqr.2 c, qf1Of]
    cases qf1Of φ₁ <;> cases qf1Of φ₂ <;> simp [qf1Mul, qf1Eval, pow_add]
  | .ex _, hqr, _ | .all _, hqr, _ => by simp at hqr

private lemma rank1_equiv_of_pow_rules {S : Type s} [CommSemiring S] {A : Type w} {B : Type w'}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (πA : Interp monadicLang A S) (πB : Interp monadicLang B S)
    (hAneg : ∀ a : A, πA ⟨1, (), false, fun _ ↦ a⟩ = 0)
    (hBneg : ∀ b : B, πB ⟨1, (), false, fun _ ↦ b⟩ = 0)
    (hAx : ∀ (a : A) (i j : ℕ),
      πA ⟨1, (), true, fun _ ↦ a⟩ ^ i + πA ⟨1, (), true, fun _ ↦ a⟩ ^ j =
        πA ⟨1, (), true, fun _ ↦ a⟩ ^ min i j)
    (hBx : ∀ (b : B) (i j : ℕ),
      πB ⟨1, (), true, fun _ ↦ b⟩ ^ i + πB ⟨1, (), true, fun _ ↦ b⟩ ^ j =
        πB ⟨1, (), true, fun _ ↦ b⟩ ^ min i j)
    (h1 : (∑ _ : A, (1 : S)) = ∑ _ : B, (1 : S))
    (hpow : ∀ k : ℕ, 1 ≤ k → (∑ a : A, πA ⟨1, (), true, fun _ ↦ a⟩ ^ k) =
      ∑ b : B, πB ⟨1, (), true, fun _ ↦ b⟩ ^ k)
    (hprod : (∏ a : A, πA ⟨1, (), true, fun _ ↦ a⟩) =
      ∏ b : B, πB ⟨1, (), true, fun _ ↦ b⟩) :
    Interp.RankEquivFin 1 πA Fin.elim0 πB Fin.elim0 := by
  let rec aux : ∀ (φ : NNFFormula monadicLang 0), φ.qr ≤ 1 →
      πA.evalFin φ Fin.elim0 = πB.evalFin φ Fin.elim0
    | .verum, _ | .falsum, _ => by simp
    | .eq i _, _ | .ne i _, _ => i.elim0
    | .lit ⟨arity, rel, _, args⟩, _ => match arity, rel with | 1, () => (args 0).elim0
    | .disj φ₁ φ₂, hqr => by
      simp only [NNFFormula.qr_disj, max_le_iff] at hqr
      rw [Interp.evalFin_disj, Interp.evalFin_disj, aux φ₁ hqr.1, aux φ₂ hqr.2]
    | .conj φ₁ φ₂, hqr => by
      simp only [NNFFormula.qr_conj, max_le_iff] at hqr
      rw [Interp.evalFin_conj, Interp.evalFin_conj, aux φ₁ hqr.1, aux φ₂ hqr.2]
    | .ex ψ, hqr => by
      rw [NNFFormula.qr_ex] at hqr; rw [Interp.evalFin_ex, Interp.evalFin_ex]
      simp only [qf1_eval_spec πA hAneg hAx ψ (by omega), qf1_eval_spec πB hBneg hBx ψ (by omega)]
      cases qf1Of ψ with
      | none => simp [qf1Eval]
      | some k => cases k with
        | zero => simpa [qf1Eval] using h1
        | succ k => exact hpow (k + 1) (Nat.succ_pos k)
    | .all ψ, hqr => by
      rw [NNFFormula.qr_all] at hqr; rw [Interp.evalFin_all, Interp.evalFin_all]
      simp only [qf1_eval_spec πA hAneg hAx ψ (by omega), qf1_eval_spec πB hBneg hBx ψ (by omega)]
      cases qf1Of ψ with
      | none =>
        obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
        simp [qf1Eval, Finset.prod_eq_zero (Finset.mem_univ a₀),
          Finset.prod_eq_zero (Finset.mem_univ b₀)]
      | some k => simp only [qf1Eval, Finset.prod_pow, hprod]
  exact (Interp.rankEquivFin_def ..).mpr aux

end SharedHelpers

/-! ### Part 1: `prop-V1equiv` and Tropical/Viterbi rank-1 counterexamples (`L947–993`) -/

section TropViterbiRank1

private lemma trop_pow_cost (x : TropSemiring) (k : ℕ) : (x ^ k).cost = (k : ℝ≥0∞) * x.cost := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, TropSemiring.mul_cost, ih, Nat.cast_succ, add_mul, one_mul]

private lemma trop_pow_add (x : TropSemiring) (a b : ℕ) : x ^ a + x ^ b = x ^ min a b :=
  TropSemiring.ext <| by
    simp only [TropSemiring.add_cost, trop_pow_cost]
    rcases le_total a b with h | h
    · rw [Nat.min_eq_left h, min_eq_left (mul_le_mul_left (Nat.cast_le.mpr h) x.cost)]
    · rw [Nat.min_eq_right h, min_eq_right (mul_le_mul_left (Nat.cast_le.mpr h) x.cost)]

private lemma trop_sum_pow {α : Type*} (s : Finset α) (f : α → TropSemiring) {k : ℕ} (hk : 1 ≤ k) :
    (∑ a ∈ s, f a) ^ k = ∑ a ∈ s, (f a) ^ k := by
  classical
  have hadd (x y : TropSemiring) : (x + y) ^ k = x ^ k + y ^ k := TropSemiring.ext <| by
    simp only [trop_pow_cost, TropSemiring.add_cost]
    rcases le_total x.cost y.cost with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_right h _)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_right h _)]
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (by omega : k ≠ 0)]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

private lemma trop_sum_one {C : Type*} [Fintype C] [Nonempty C] :
    (∑ _ : C, (1 : TropSemiring)) = 1 := by
  have hs : ∀ {n : ℕ}, 1 ≤ n → (∑ _ : Fin n, (1 : TropSemiring)) = 1 := by
    intro n hn; induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hn with h | h
      · obtain rfl : n = 0 := by omega
        simp
      · rw [Fin.sum_univ_castSucc, ih (by omega)]; exact TropSemiring.ext (by simp)
  rw [← Equiv.sum_comp (Fintype.equivFin C).symm]; exact hs Fintype.card_pos

/-- **Proposition (`prop-V1equiv`)**: two finite nonempty `TropSemiring`-interpretations over
`monadicLang` assigning `0` (`∞`) to all negative literals with the same existential sum (`min`)
and universal product (`∑`) on positive literals are `1`-equivalent (`BrinkeGraedelMrkonjic.tex`
L977–984). -/
theorem prop_V1equiv {A : Type w} {B : Type w'} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (πA : Interp monadicLang A TropSemiring) (πB : Interp monadicLang B TropSemiring)
    (hAneg : ∀ a : A, πA ⟨1, (), false, fun _ ↦ a⟩ = 0)
    (hBneg : ∀ b : B, πB ⟨1, (), false, fun _ ↦ b⟩ = 0)
    (hmin : (∑ a : A, πA ⟨1, (), true, fun _ ↦ a⟩) = ∑ b : B, πB ⟨1, (), true, fun _ ↦ b⟩)
    (hsum : (∏ a : A, πA ⟨1, (), true, fun _ ↦ a⟩) = ∏ b : B, πB ⟨1, (), true, fun _ ↦ b⟩) :
    Interp.RankEquivFin 1 πA Fin.elim0 πB Fin.elim0 :=
  rank1_equiv_of_pow_rules πA πB hAneg hBneg (fun a ↦ trop_pow_add _) (fun b ↦ trop_pow_add _)
    (trop_sum_one.trans trop_sum_one.symm)
    (fun k hk ↦ by rw [← trop_sum_pow Finset.univ _ hk, ← trop_sum_pow Finset.univ _ hk, hmin])
    hsum

/-- First `prop-V1equiv` counterexample interpretation `π_A` on `Fin 3` with `R`-costs `(0, 1, 1)`
(`BrinkeGraedelMrkonjic.tex` L954–960). -/
noncomputable def propV1_exA : Interp monadicLang (Fin 3) TropSemiring :=
  monPosInterp' ![⟨0⟩, ⟨1⟩, ⟨1⟩]
/-- Second `prop-V1equiv` counterexample interpretation `π_B` on `Fin 2` with `R`-costs `(0, 2)`
(`BrinkeGraedelMrkonjic.tex` L961–966). -/
noncomputable def propV1_exB : Interp monadicLang (Fin 2) TropSemiring :=
  monPosInterp' ![⟨0⟩, ⟨2⟩]

theorem propV1_exA_isModelDefining : propV1_exA.IsModelDefining :=
  monPosInterp'_isModelDefining fun i h ↦ by
    have hc := congrArg TropSemiring.cost h; fin_cases i <;> simp at hc
theorem propV1_exB_isModelDefining : propV1_exB.IsModelDefining :=
  monPosInterp'_isModelDefining fun i h ↦ by
    have hc := congrArg TropSemiring.cost h; fin_cases i <;> simp at hc

theorem propV1_ex_rankEquivFin_one :
    Interp.RankEquivFin 1 propV1_exA Fin.elim0 propV1_exB Fin.elim0 :=
  prop_V1equiv propV1_exA propV1_exB (fun _ ↦ rfl) (fun _ ↦ rfl)
    (TropSemiring.ext (by simp [propV1_exA, propV1_exB, Fin.sum_univ_three, Fin.sum_univ_two]))
    (TropSemiring.ext (by
      simp only [propV1_exA, propV1_exB, monPosInterp'_true, Fin.prod_univ_three, Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, TropSemiring.mul_cost,
        zero_add]; norm_num))

theorem propV1_ex_not_efWin_one : ¬ EFWin 1 propV1_exA Fin.elim0 propV1_exB Fin.elim0 :=
  not_efWin_one_monadic' propV1_exA propV1_exB 1 fun y h ↦ by
    have hc := congrArg TropSemiring.cost h; fin_cases y <;> simp [propV1_exA, propV1_exB] at hc

/-- Rank-1 finite and infinitary completeness failures on `TropSemiring` (`L971–975`, Fig. 1). -/
theorem tropSemiring_rank1_completeness_failures :
    ¬ GmCompleteFin TropSemiring 1 ∧ (∀ {n : ℕ}, 1 ≤ n → ¬ CGmCompleteFin TropSemiring n 1) ∧
    ¬ BGmCompleteFin TropSemiring 1 ∧ ¬ GmComplete TropSemiring 1 ∧
    (∀ {n : ℕ}, 1 ≤ n → ¬ CGmComplete TropSemiring n 1) ∧ ¬ BGmComplete TropSemiring 1 :=
  not_rank1_of_inj_hom (RingHom.id TropSemiring) Function.injective_id propV1_exA propV1_exB
    propV1_exA_isModelDefining propV1_exB_isModelDefining propV1_ex_not_efWin_one
    propV1_ex_rankEquivFin_one

/-- Rank-1 finite and infinitary completeness failures on `ViterbiSemiring` (Figure 1). -/
theorem viterbiSemiring_rank1_completeness_failures :
    ¬ GmCompleteFin ViterbiSemiring 1 ∧ (∀ {n : ℕ}, 1 ≤ n → ¬ CGmCompleteFin ViterbiSemiring n 1) ∧
    ¬ BGmCompleteFin ViterbiSemiring 1 ∧ ¬ GmComplete ViterbiSemiring 1 ∧
    (∀ {n : ℕ}, 1 ≤ n → ¬ CGmComplete ViterbiSemiring n 1) ∧ ¬ BGmComplete ViterbiSemiring 1 :=
  not_rank1_of_inj_hom viterbiTropRingEquiv.symm.toRingHom viterbiTropRingEquiv.symm.injective
    propV1_exA propV1_exB propV1_exA_isModelDefining propV1_exB_isModelDefining
    propV1_ex_not_efWin_one propV1_ex_rankEquivFin_one

end TropViterbiRank1

/-! ### Part 2: `DoubtSemiring` (`𝔻`) & `LukasiewiczSemiring` (`𝕃`) completeness failures -/

section DoubtLukasiewiczCompleteness

private noncomputable def dHalf : DoubtSemiring := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable def dTwoThirds : DoubtSemiring := ⟨2 / 3, by norm_num, by norm_num⟩
private noncomputable def dThreeFourths : DoubtSemiring := ⟨3 / 4, by norm_num, by norm_num⟩

/-- First `𝔻`-interpretation on `Fin 2` with `R`-doubts `(1/2, 2/3)` (`L939–942`). -/
noncomputable def doubtIncomplA : Interp monadicLang (Fin 2) DoubtSemiring :=
  monPosInterp' ![dHalf, dTwoThirds]
/-- Second `𝔻`-interpretation on `Fin 2` with `R`-doubts `(1/2, 3/4)` (`L939–942`). -/
noncomputable def doubtIncomplB : Interp monadicLang (Fin 2) DoubtSemiring :=
  monPosInterp' ![dHalf, dThreeFourths]

theorem doubtIncomplA_isModelDefining : doubtIncomplA.IsModelDefining :=
  monPosInterp'_isModelDefining fun i h ↦ by
    have hv := congrArg DoubtSemiring.val h; fin_cases i <;> norm_num [dHalf, dTwoThirds] at hv
theorem doubtIncomplB_isModelDefining : doubtIncomplB.IsModelDefining :=
  monPosInterp'_isModelDefining fun i h ↦ by
    have hv := congrArg DoubtSemiring.val h; fin_cases i <;> norm_num [dHalf, dThreeFourths] at hv

private def DoubtRel (p₀ p₁ q₀ q₁ : DoubtSemiring) : Prop :=
  (p₀ = 0 ∧ p₁ = 0 ∧ q₀ = 0 ∧ q₁ = 0) ∨ (p₀ = 1 ∧ p₁ = 1 ∧ q₀ = 1 ∧ q₁ = 1) ∨
  (p₀ = dHalf ∧ p₁ = dHalf ∧ q₀ = dHalf ∧ q₁ = dHalf) ∨
  (p₀ = dHalf ∧ p₁ = dTwoThirds ∧ q₀ = dHalf ∧ q₁ = dThreeFourths) ∨
  (p₀ = dTwoThirds ∧ p₁ = dHalf ∧ q₀ = dThreeFourths ∧ q₁ = dHalf)

private lemma doubtRel_add {p₀ p₁ q₀ q₁ p₀' p₁' q₀' q₁' : DoubtSemiring}
    (h₁ : DoubtRel p₀ p₁ q₀ q₁) (h₂ : DoubtRel p₀' p₁' q₀' q₁') :
    DoubtRel (p₀ + p₀') (p₁ + p₁') (q₀ + q₀') (q₁ + q₁') := by
  have h1a (x : DoubtSemiring) : 1 + x = 1 := DoubtSemiring.ext (by simp [min_eq_left x.nonneg])
  have ha1 (x : DoubtSemiring) : x + 1 = 1 := DoubtSemiring.ext (by simp [min_eq_right x.nonneg])
  have hhh : dHalf + dHalf = dHalf := DoubtSemiring.ext (by simp [dHalf])
  have hh2 : dHalf + dTwoThirds = dHalf := DoubtSemiring.ext (by norm_num [dHalf, dTwoThirds])
  have h2h : dTwoThirds + dHalf = dHalf := DoubtSemiring.ext (by norm_num [dHalf, dTwoThirds])
  have h22 : dTwoThirds + dTwoThirds = dTwoThirds := DoubtSemiring.ext (by simp [dTwoThirds])
  have hh3 : dHalf + dThreeFourths = dHalf := DoubtSemiring.ext (by norm_num [dHalf, dThreeFourths])
  have h3h : dThreeFourths + dHalf = dHalf := DoubtSemiring.ext (by norm_num [dHalf, dThreeFourths])
  have h33 : dThreeFourths + dThreeFourths = dThreeFourths :=
    DoubtSemiring.ext (by simp [dThreeFourths])
  rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [DoubtRel, *]

private lemma doubtRel_mul {p₀ p₁ q₀ q₁ p₀' p₁' q₀' q₁' : DoubtSemiring}
    (h₁ : DoubtRel p₀ p₁ q₀ q₁) (h₂ : DoubtRel p₀' p₁' q₀' q₁') :
    DoubtRel (p₀ * p₀') (p₁ * p₁') (q₀ * q₀') (q₁ * q₁') := by
  have hz {x y : DoubtSemiring} (hx : 1 / 2 ≤ x.val) (hy : 1 / 2 ≤ y.val) : x * y = 0 :=
    DoubtSemiring.ext (by
      simp only [DoubtSemiring.mul_val, DoubtSemiring.zero_val]; exact min_eq_right (by linarith))
  have hh : (1 / 2 : ℝ) ≤ dHalf.val := by norm_num [dHalf]
  have h2 : (1 / 2 : ℝ) ≤ dTwoThirds.val := by norm_num [dTwoThirds]
  have h3 : (1 / 2 : ℝ) ≤ dThreeFourths.val := by norm_num [dThreeFourths]
  rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp [DoubtRel, hz hh hh, hz hh h2, hz h2 hh, hz h2 h2, hz hh h3, hz h3 hh, hz h3 h3]

theorem doubtIncompl_elemEquivFin :
    Interp.ElemEquivFin doubtIncomplA Fin.elim0 doubtIncomplB Fin.elim0 :=
  fin2_elemEquivFin_of_invariant dHalf dTwoThirds dHalf dThreeFourths DoubtRel
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))))
    doubtRel_add doubtRel_mul fun h ↦ by
      rcases h with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩ |
        ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
      · exact h1.trans h3.symm
      · exact h1.trans h3.symm
      · exact h1.trans h3.symm
      · exfalso; have := congrArg DoubtSemiring.val (h1.symm.trans h2)
        norm_num [dHalf, dTwoThirds] at this
      · exfalso; have := congrArg DoubtSemiring.val (h1.symm.trans h2)
        norm_num [dHalf, dTwoThirds] at this

theorem doubtIncompl_not_efWin_one :
    ¬ EFWin 1 doubtIncomplA Fin.elim0 doubtIncomplB Fin.elim0 :=
  not_efWin_one_monadic' doubtIncomplA doubtIncomplB 1 fun y h ↦ by
    have hv := congrArg DoubtSemiring.val h
    fin_cases y <;> norm_num [doubtIncomplA, doubtIncomplB, dHalf, dTwoThirds, dThreeFourths] at hv

/-- Finite and infinitary completeness failures on `DoubtSemiring` (`L939–942`, Fig. 1). -/
theorem doubtSemiring_completeness_failures :
    ((∀ {m : ℕ}, 1 ≤ m → ¬ GmCompleteFin DoubtSemiring m) ∧
     (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmCompleteFin DoubtSemiring n m) ∧
     (∀ {m : ℕ}, 1 ≤ m → ¬ BGmCompleteFin DoubtSemiring m) ∧ ¬ GCompleteFin DoubtSemiring) ∧
    ((∀ {m : ℕ}, 1 ≤ m → ¬ GmComplete DoubtSemiring m) ∧
     (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmComplete DoubtSemiring n m) ∧
     (∀ {m : ℕ}, 1 ≤ m → ¬ BGmComplete DoubtSemiring m) ∧ ¬ GComplete DoubtSemiring) :=
  not_bothCompletes_of_inj_elem (RingHom.id DoubtSemiring) Function.injective_id doubtIncomplA
    doubtIncomplB doubtIncomplA_isModelDefining doubtIncomplB_isModelDefining
    doubtIncompl_not_efWin_one doubtIncompl_elemEquivFin

/-- Finite and infinitary completeness failures on `LukasiewiczSemiring` (`L939–942`, Fig. 1). -/
theorem lukasiewiczSemiring_completeness_failures :
    ((∀ {m : ℕ}, 1 ≤ m → ¬ GmCompleteFin LukasiewiczSemiring m) ∧
     (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmCompleteFin LukasiewiczSemiring n m) ∧
     (∀ {m : ℕ}, 1 ≤ m → ¬ BGmCompleteFin LukasiewiczSemiring m) ∧
     ¬ GCompleteFin LukasiewiczSemiring) ∧
    ((∀ {m : ℕ}, 1 ≤ m → ¬ GmComplete LukasiewiczSemiring m) ∧
     (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmComplete LukasiewiczSemiring n m) ∧
     (∀ {m : ℕ}, 1 ≤ m → ¬ BGmComplete LukasiewiczSemiring m) ∧
     ¬ GComplete LukasiewiczSemiring) :=
  not_bothCompletes_of_inj_elem lukasiewiczDoubtRingEquiv.symm.toRingHom
    lukasiewiczDoubtRingEquiv.symm.injective doubtIncomplA doubtIncomplB
    doubtIncomplA_isModelDefining doubtIncomplB_isModelDefining
    doubtIncompl_not_efWin_one doubtIncompl_elemEquivFin

end DoubtLukasiewiczCompleteness

/-! ### Part 3: `BoolPolySemiring X` (`𝔹[X]`, `[Nonempty X]`) finite completeness failures -/

section BoolPolyCompleteness

private noncomputable def unitMon (k : ℕ) : Unit →₀ ℕ := Finsupp.single () k
private lemma unitMon_eq (m : Unit →₀ ℕ) : unitMon (m ()) = m :=
  Finsupp.ext fun u ↦ by cases u; simp [unitMon]
private lemma unitMon_add_eq {m : Unit →₀ ℕ} {a b : ℕ} (h : a + b = m ()) :
    unitMon a + unitMon b = m := by
  rw [← unitMon_eq m, ← h]; exact Finsupp.ext fun u ↦ by cases u; simp [unitMon]
private noncomputable def bpAll (N : ℕ) : BoolPolySemiring Unit :=
  ⟨(Finset.range (N + 1)).image unitMon⟩
private noncomputable def bpNo1 (N : ℕ) : BoolPolySemiring Unit :=
  ⟨((Finset.range (N + 1)).filter (· ≠ 1)).image unitMon⟩

private lemma mem_bpAll (N : ℕ) (m : Unit →₀ ℕ) : m ∈ (bpAll N).monoms ↔ m () ≤ N := by
  simp only [bpAll, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨k, _, hkm⟩ ↦ by rw [← hkm]; simp only [unitMon, Finsupp.single_eq_same]; omega,
    fun hm ↦ ⟨m (), by omega, unitMon_eq m⟩⟩
private lemma mem_bpNo1 (N : ℕ) (m : Unit →₀ ℕ) :
    m ∈ (bpNo1 N).monoms ↔ m () ≤ N ∧ m () ≠ 1 := by
  simp only [bpNo1, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨k, ⟨_, _⟩, hkm⟩ ↦ by rw [← hkm]; simp only [unitMon, Finsupp.single_eq_same]; omega,
    fun hm ↦ ⟨m (), ⟨by omega, hm.2⟩, unitMon_eq m⟩⟩

private lemma bpAll_mul_bpAll (a b : ℕ) : bpAll a * bpAll b = bpAll (a + b) := by
  ext m; simp only [BoolPolySemiring.mem_mul, mem_bpAll]
  refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ?_, fun hm ↦
    ⟨unitMon (min (m ()) a), by simp only [unitMon, Finsupp.single_eq_same]; omega,
      unitMon (m () - min (m ()) a), by simp only [unitMon, Finsupp.single_eq_same]; omega,
      unitMon_add_eq (by omega)⟩⟩
  have h := congrFun (congrArg DFunLike.coe huv) (); simp only [Finsupp.add_apply] at h; omega

private lemma bpAll_mul_bpNo1 {a b : ℕ} (ha : 1 ≤ a) (hb : 3 ≤ b) :
    bpAll a * bpNo1 b = bpAll (a + b) := by
  ext m; simp only [BoolPolySemiring.mem_mul, mem_bpAll, mem_bpNo1]
  refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ?_, fun hm ↦ ?_⟩
  · have h := congrFun (congrArg DFunLike.coe huv) (); simp only [Finsupp.add_apply] at h; omega
  · have mk (i j : ℕ) (hi : i ≤ a) (hj : j ≤ b) (hj1 : j ≠ 1) (hs : i + j = m ()) :
        ∃ u, u () ≤ a ∧ ∃ v, (v () ≤ b ∧ v () ≠ 1) ∧ u + v = m :=
      ⟨unitMon i, by simp only [unitMon, Finsupp.single_eq_same]; exact hi, unitMon j,
        by simp only [unitMon, Finsupp.single_eq_same]; exact ⟨hj, hj1⟩, unitMon_add_eq hs⟩
    by_cases hm1 : m () ≤ 1
    · exact mk (m ()) 0 (by omega) (by omega) (by omega) (by omega)
    · by_cases hmb : m () ≤ b
      · exact mk 0 (m ()) (by omega) (by omega) (by omega) (by omega)
      · exact mk (m () - b) b (by omega) le_rfl (by omega) (by omega)

private lemma bpNo1_mul_bpNo1 {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    bpNo1 a * bpNo1 b = bpNo1 (a + b) := by
  ext m; simp only [BoolPolySemiring.mem_mul, mem_bpNo1]
  refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ?_, fun ⟨hm, hm1⟩ ↦ ?_⟩
  · have h := congrFun (congrArg DFunLike.coe huv) (); simp only [Finsupp.add_apply] at h; omega
  · have mk (i j : ℕ) (hi : i ≤ a) (hi1 : i ≠ 1) (hj : j ≤ b) (hj1 : j ≠ 1) (hs : i + j = m ()) :
        ∃ u, (u () ≤ a ∧ u () ≠ 1) ∧ ∃ v, (v () ≤ b ∧ v () ≠ 1) ∧ u + v = m :=
      ⟨unitMon i, by simp only [unitMon, Finsupp.single_eq_same]; exact ⟨hi, hi1⟩, unitMon j,
        by simp only [unitMon, Finsupp.single_eq_same]; exact ⟨hj, hj1⟩, unitMon_add_eq hs⟩
    by_cases hmb : m () ≤ b
    · exact mk 0 (m ()) (by omega) (by omega) (by omega) hm1 (by omega)
    · by_cases hm1' : m () = b + 1
      · exact mk 2 (b - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact mk (m () - b) b (by omega) (by omega) le_rfl (by omega) (by omega)

private lemma bpAll_ne_bpNo1 {a b : ℕ} (ha : 1 ≤ a) : bpAll a ≠ bpNo1 b := fun h ↦ by
  have hm := (mem_bpAll a (unitMon 1)).mpr (by simp [unitMon, ha])
  rw [h, mem_bpNo1] at hm; simp [unitMon] at hm

private def BPRel (p₀ p₁ q₀ q₁ : BoolPolySemiring Unit) : Prop :=
  (p₀ = 0 ∧ p₁ = 0 ∧ q₀ = 0 ∧ q₁ = 0) ∨ (p₀ = 1 ∧ p₁ = 1 ∧ q₀ = 1 ∧ q₁ = 1) ∨
  ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ p₀ = bpAll a ∧ p₁ = bpAll b ∧
    ((q₀ = bpAll a ∧ q₁ = bpAll b) ∨ (3 ≤ b ∧ q₀ = bpAll a ∧ q₁ = bpNo1 b) ∨
     (3 ≤ a ∧ q₀ = bpNo1 a ∧ q₁ = bpAll b))

private lemma bpRel_add {p₀ p₁ q₀ q₁ p₀' p₁' q₀' q₁' : BoolPolySemiring Unit}
    (h₁ : BPRel p₀ p₁ q₀ q₁) (h₂ : BPRel p₀' p₁' q₀' q₁') :
    BPRel (p₀ + p₀') (p₁ + p₁') (q₀ + q₀') (q₁ + q₁') := by
  have h1a (N : ℕ) : 1 + bpAll N = bpAll N := by
    ext m; simp only [BoolPolySemiring.mem_add, BoolPolySemiring.mem_one, mem_bpAll]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ by subst h0; simp) id, Or.inr⟩
  have h1n (N : ℕ) : 1 + bpNo1 N = bpNo1 N := by
    ext m; simp only [BoolPolySemiring.mem_add, BoolPolySemiring.mem_one, mem_bpNo1]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ by subst h0; simp) id, Or.inr⟩
  have haa (a b : ℕ) : bpAll a + bpAll b = bpAll (max a b) := by
    ext m; simp only [BoolPolySemiring.mem_add, mem_bpAll, le_max_iff]
  have han {a b : ℕ} (ha : 1 ≤ a) : bpAll a + bpNo1 b = bpAll (max a b) := by
    ext m; simp only [BoolPolySemiring.mem_add, mem_bpAll, mem_bpNo1]; omega
  have hna {a b : ℕ} (hb : 1 ≤ b) : bpNo1 a + bpAll b = bpAll (max a b) := by
    rw [add_comm, han hb, max_comm]
  have hnn (a b : ℕ) : bpNo1 a + bpNo1 b = bpNo1 (max a b) := by
    ext m; simp only [BoolPolySemiring.mem_add, mem_bpNo1]; omega
  rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨a, b, ha, hb, rfl, rfl, hq₁⟩
  · simpa only [zero_add] using h₂
  · rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨c, d, hc, hd, rfl, rfl, hq₂⟩
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inl (by have h11 : (1 : BoolPolySemiring Unit) + 1 = 1 := by ext; simp
                               simp [h11]))
    · refine Or.inr (Or.inr ⟨c, d, hc, hd, h1a c, h1a d, ?_⟩)
      rcases hq₂ with ⟨rfl, rfl⟩ | ⟨hd3, rfl, rfl⟩ | ⟨hc3, rfl, rfl⟩ <;> simp [*]
  · rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨c, d, hc, hd, rfl, rfl, hq₂⟩
    · exact Or.inr (Or.inr ⟨a, b, ha, hb, add_zero _, add_zero _, by simpa using hq₁⟩)
    · have ha1 (N : ℕ) := (add_comm (bpAll N) 1).trans (h1a N)
      have hn1 (N : ℕ) := (add_comm (bpNo1 N) 1).trans (h1n N)
      refine Or.inr (Or.inr ⟨a, b, ha, hb, ha1 a, ha1 b, ?_⟩)
      rcases hq₁ with ⟨rfl, rfl⟩ | ⟨hb3, rfl, rfl⟩ | ⟨ha3, rfl, rfl⟩ <;> simp [*]
    · refine Or.inr (Or.inr ⟨max a c, max b d, le_max_of_le_left ha, le_max_of_le_left hb,
        haa a c, haa b d, ?_⟩)
      rcases hq₁ with ⟨rfl, rfl⟩ | ⟨hb3, rfl, rfl⟩ | ⟨ha3, rfl, rfl⟩ <;>
      rcases hq₂ with ⟨rfl, rfl⟩ | ⟨hd3, rfl, rfl⟩ | ⟨hc3, rfl, rfl⟩ <;>
        simp [le_max_of_le_left, *]

private lemma bpRel_mul {p₀ p₁ q₀ q₁ p₀' p₁' q₀' q₁' : BoolPolySemiring Unit}
    (h₁ : BPRel p₀ p₁ q₀ q₁) (h₂ : BPRel p₀' p₁' q₀' q₁') :
    BPRel (p₀ * p₀') (p₁ * p₁') (q₀ * q₀') (q₁ * q₁') := by
  have hna {a b : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) : bpNo1 a * bpAll b = bpAll (a + b) := by
    rw [mul_comm, bpAll_mul_bpNo1 hb ha, add_comm]
  rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨a, b, ha, hb, rfl, rfl, hq₁⟩
  · exact Or.inl (by simp)
  · simpa only [one_mul] using h₂
  · rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨c, d, hc, hd, rfl, rfl, hq₂⟩
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr ⟨a, b, ha, hb, mul_one _, mul_one _, by simpa using hq₁⟩)
    · refine Or.inr (Or.inr ⟨a + c, b + d, by omega, by omega,
        bpAll_mul_bpAll a c, bpAll_mul_bpAll b d, ?_⟩)
      rcases hq₁ with ⟨rfl, rfl⟩ | ⟨hb3, rfl, rfl⟩ | ⟨ha3, rfl, rfl⟩ <;>
      rcases hq₂ with ⟨rfl, rfl⟩ | ⟨hd3, rfl, rfl⟩ | ⟨hc3, rfl, rfl⟩
      · exact Or.inl ⟨bpAll_mul_bpAll a c, bpAll_mul_bpAll b d⟩
      · exact Or.inl ⟨bpAll_mul_bpAll a c, bpAll_mul_bpNo1 hb hd3⟩
      · exact Or.inl ⟨bpAll_mul_bpNo1 ha hc3, bpAll_mul_bpAll b d⟩
      · exact Or.inl ⟨bpAll_mul_bpAll a c, hna hb3 hd⟩
      · exact Or.inr (Or.inl ⟨by omega, bpAll_mul_bpAll a c, bpNo1_mul_bpNo1 hb3 hd3⟩)
      · exact Or.inl ⟨bpAll_mul_bpNo1 ha hc3, hna hb3 hd⟩
      · exact Or.inl ⟨hna ha3 hc, bpAll_mul_bpAll b d⟩
      · exact Or.inl ⟨hna ha3 hc, bpAll_mul_bpNo1 hb hd3⟩
      · exact Or.inr (Or.inr ⟨by omega, bpNo1_mul_bpNo1 ha3 hc3, bpAll_mul_bpAll b d⟩)

private noncomputable def boolPolyUnitMap {X : Type u} (x₀ : X) :
    BoolPolySemiring Unit →+* BoolPolySemiring X where
  toFun p := by classical exact ⟨p.monoms.image fun m ↦ Finsupp.single x₀ (m ())⟩
  map_zero' := by
    classical
    ext; simp
  map_one' := by
    classical
    ext m; simp only [BoolPolySemiring.mem_one, Finset.mem_image, exists_eq_left,
      Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_zero, eq_comm]
  map_add' p q := by
    classical
    ext; simp [or_and_right, exists_or]
  map_mul' p q := by
    classical
    ext m; simp only [BoolPolySemiring.mem_mul, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨Finsupp.single x₀ (a ()), ⟨a, ha, rfl⟩, Finsupp.single x₀ (b ()), ⟨b, hb, rfl⟩,
        by rw [← Finsupp.single_add, Finsupp.add_apply]⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by rw [Finsupp.add_apply, Finsupp.single_add]⟩

private lemma boolPolyUnitMap_injective {X : Type u} (x₀ : X) :
    Function.Injective (boolPolyUnitMap x₀) := by
  classical
  intro p q hpq; ext m
  have hm := congrArg (fun r : BoolPolySemiring X ↦ Finsupp.single x₀ (m ()) ∈ r.monoms) hpq
  change (Finsupp.single x₀ (m ()) ∈ p.monoms.image _) =
    (Finsupp.single x₀ (m ()) ∈ q.monoms.image _) at hm
  simp only [Finset.mem_image] at hm
  have hs (a : Unit →₀ ℕ) : Finsupp.single x₀ (a ()) = Finsupp.single x₀ (m ()) ↔ a = m :=
    ⟨fun h ↦ Finsupp.ext fun u ↦ by
        cases u; simpa using congrFun (congrArg DFunLike.coe h) x₀, fun h ↦ h ▸ rfl⟩
  simpa [hs] using hm

/-- Finite completeness failures of `G_m`, `CG_m^n`, `BG_m`, and `G` on `BoolPolySemiring X`
for any nonempty `X` (`BrinkeGraedelMrkonjic.tex` L939–942, Figure 1). -/
theorem boolPolySemiring_fin_completeness_failures (X : Type u) [Nonempty X] :
    (∀ {m : ℕ}, 1 ≤ m → ¬ GmCompleteFin (BoolPolySemiring X) m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmCompleteFin (BoolPolySemiring X) n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → ¬ BGmCompleteFin (BoolPolySemiring X) m) ∧
    ¬ GCompleteFin (BoolPolySemiring X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let πA0 := monPosInterp' ![bpAll 1, bpAll 3]; let πB0 := monPosInterp' ![bpAll 1, bpNo1 3]
  have hA0 : πA0.IsModelDefining := monPosInterp'_isModelDefining fun i h ↦ by
    have hm : (0 : Unit →₀ ℕ) ∈ (![bpAll 1, bpAll 3] i).monoms := by
      fin_cases i <;> simp [mem_bpAll]
    rw [h] at hm; exact BoolPolySemiring.notMem_zero 0 hm
  have hB0 : πB0.IsModelDefining := monPosInterp'_isModelDefining fun i h ↦ by
    have hm : (0 : Unit →₀ ℕ) ∈ (![bpAll 1, bpNo1 3] i).monoms := by
      fin_cases i <;> simp [mem_bpAll, mem_bpNo1]
    rw [h] at hm; exact BoolPolySemiring.notMem_zero 0 hm
  have hnw0 : ¬ EFWin 1 πA0 Fin.elim0 πB0 Fin.elim0 := not_efWin_one_monadic' πA0 πB0 1 fun y h ↦ by
    fin_cases y
    · have hm := (mem_bpAll 3 (unitMon 2)).mpr (by simp [unitMon])
      change bpAll 3 = bpAll 1 at h; rw [h, mem_bpAll] at hm; simp [unitMon] at hm
    · exact bpAll_ne_bpNo1 (by omega : 1 ≤ 3) h
  have he0 : Interp.ElemEquivFin πA0 Fin.elim0 πB0 Fin.elim0 :=
    fin2_elemEquivFin_of_invariant (bpAll 1) (bpAll 3) (bpAll 1) (bpNo1 3) BPRel
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
      (Or.inr (Or.inr ⟨1, 3, le_rfl, by omega, rfl, rfl, Or.inr (Or.inl ⟨le_rfl, rfl, rfl⟩)⟩))
      (Or.inr (Or.inr ⟨3, 1, by omega, le_rfl, rfl, rfl, Or.inr (Or.inr ⟨le_rfl, rfl, rfl⟩)⟩))
      bpRel_add bpRel_mul fun h ↦ by
        rcases h with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩ |
          ⟨_, _, ha, hb, hp0, _, ⟨hq0, _⟩ | ⟨_, hq0, hq1⟩ | ⟨_, hq0, hq1⟩⟩
        · exact h1.trans h3.symm
        · exact h1.trans h3.symm
        · exact hp0.trans hq0.symm
        · exact absurd (hq0.symm.trans hq1) (bpAll_ne_bpNo1 ha)
        · exact absurd (hq1.symm.trans hq0) (bpAll_ne_bpNo1 hb)
  exact not_finCompletes_of_inj_elem (boolPolyUnitMap x₀) (boolPolyUnitMap_injective x₀)
    πA0 πB0 hA0 hB0 hnw0 he0

end BoolPolyCompleteness

/-! ### Part 4: `SorbSemiring X` (`𝕊[X]`) & `SorbInfSemiring X` (`𝕊^∞[X]`) completeness failures -/

section SorbCompleteness

private def mkExp (a b : ℕ) : Bool → ℕ := fun x ↦ if x then b else a
private lemma mkExp_add_le {a b c e : ℕ} {m : Bool → ℕ}
    (hf : a + c ≤ m false) (ht : b + e ≤ m true) : mkExp a b + mkExp c e ≤ m :=
  fun x ↦ by cases x <;> simpa [mkExp]
private def sorbU : SorbSemiring Bool :=
  SorbSemiring.monom (mkExp 2 0) + SorbSemiring.monom (mkExp 1 1) + SorbSemiring.monom (mkExp 0 2)
private def sorbW : SorbSemiring Bool :=
  SorbSemiring.monom (mkExp 2 0) + SorbSemiring.monom (mkExp 0 2)

private lemma mem_sorbU (m : Bool → ℕ) : m ∈ sorbU.carrier ↔ 2 ≤ m false + m true := by
  simp only [sorbU, SorbSemiring.mem_add, SorbSemiring.mem_monom, Pi.le_def, Bool.forall_bool,
    mkExp, Bool.false_eq_true, ↓reduceIte]; omega
private lemma mem_sorbW (m : Bool → ℕ) : m ∈ sorbW.carrier ↔ 2 ≤ m false ∨ 2 ≤ m true := by
  simp only [sorbW, SorbSemiring.mem_add, SorbSemiring.mem_monom, Pi.le_def, Bool.forall_bool,
    mkExp, Bool.false_eq_true, ↓reduceIte]; omega

private lemma mem_sorbU_pow (d : ℕ) (m : Bool → ℕ) :
    m ∈ (sorbU ^ d).carrier ↔ 2 * d ≤ m false + m true := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, SorbSemiring.mem_mul]; refine ⟨?_, ?_⟩
    · rintro ⟨m₁, hm₁, m₂, hm₂, hle⟩
      have := (ih m₁).mp hm₁; have := (mem_sorbU m₂).mp hm₂
      have hf := hle false; have ht := hle true; simp only [Pi.add_apply] at hf ht; omega
    · intro hm
      have hmk (a b c e : ℕ) (h1 : 2 * d ≤ a + b) (h2 : 2 ≤ c + e)
          (hf : a + c ≤ m false) (ht : b + e ≤ m true) :
          ∃ m₁ ∈ (sorbU ^ d).carrier, ∃ m₂ ∈ sorbU.carrier, m₁ + m₂ ≤ m :=
        ⟨mkExp a b, (ih _).mpr (by simp [mkExp]; omega), mkExp c e,
          (mem_sorbU _).mpr (by simp [mkExp]; omega), mkExp_add_le hf ht⟩
      by_cases hf : 2 ≤ m false
      · exact hmk (m false - 2) (m true) 2 0 (by omega) (by omega) (by omega) (by omega)
      · by_cases ht : 2 ≤ m true
        · exact hmk (m false) (m true - 2) 0 2 (by omega) (by omega) (by omega) (by omega)
        · exact hmk (m false - 1) (m true - 1) 1 1 (by omega) (by omega) (by omega) (by omega)

private lemma mem_sorbW_pow (d : ℕ) (m : Bool → ℕ) :
    m ∈ (sorbW ^ d).carrier ↔ ∃ k ≤ d, 2 * k ≤ m false ∧ 2 * (d - k) ≤ m true := by
  induction d generalizing m with
  | zero =>
    simp only [pow_zero, SorbSemiring.mem_one, true_iff]; exact ⟨0, le_rfl, by omega, by omega⟩
  | succ d ih =>
    rw [pow_succ, SorbSemiring.mem_mul]; refine ⟨?_, ?_⟩
    · rintro ⟨m₁, hm₁, m₂, hm₂, hle⟩
      obtain ⟨k, _, _, _⟩ := (ih m₁).mp hm₁
      have hf := hle false; have ht := hle true; simp only [Pi.add_apply] at hf ht
      rcases (mem_sorbW m₂).mp hm₂ with _ | _
      · exact ⟨k + 1, by omega, by omega, by omega⟩
      · exact ⟨k, by omega, by omega, by omega⟩
    · rintro ⟨k, hk, hf, ht⟩; by_cases hk0 : k = 0
      · subst hk0
        exact ⟨mkExp 0 (2 * d), (ih _).mpr ⟨0, by omega, by simp [mkExp], by simp [mkExp]⟩,
          mkExp 0 2, (mem_sorbW _).mpr (by simp [mkExp]), mkExp_add_le (by omega) (by omega)⟩
      · exact ⟨mkExp (2 * (k - 1)) (2 * (d + 1 - k)),
          (ih _).mpr ⟨k - 1, by omega, by simp [mkExp], by simp [mkExp]; omega⟩,
          mkExp 2 0, (mem_sorbW _).mpr (by simp [mkExp]), mkExp_add_le (by omega) (by omega)⟩

private lemma sorbW_pow_le_sorbU_pow (d : ℕ) : sorbW ^ d ≤ sorbU ^ d := fun m hm ↦ by
  obtain ⟨k, _, _, _⟩ := (mem_sorbW_pow d m).mp hm; exact (mem_sorbU_pow d m).mpr (by omega)
private lemma sorbU_pow_succ_le_sorbW_pow (d : ℕ) : sorbU ^ (d + 1) ≤ sorbW ^ d := fun m hm ↦ by
  have h := (mem_sorbU_pow (d + 1) m).mp hm
  exact (mem_sorbW_pow d m).mpr ⟨min (m false / 2) d, Nat.min_le_right _ _, by omega, by omega⟩
private lemma sorbU_pow_antitone {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : sorbU ^ d₂ ≤ sorbU ^ d₁ :=
  fun m hm ↦ (mem_sorbU_pow d₁ m).mpr (by have := (mem_sorbU_pow d₂ m).mp hm; omega)

private lemma sorbU_pow_mul_sorbW_pow {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    sorbU ^ a * sorbW ^ b = sorbU ^ (a + b) := by
  have huw : sorbU * sorbW = sorbU ^ 2 := by
    ext m; rw [SorbSemiring.mem_mul, mem_sorbU_pow]; refine ⟨?_, ?_⟩
    · rintro ⟨m₁, hm₁, m₂, hm₂, hle⟩
      have := (mem_sorbU m₁).mp hm₁; have := (mem_sorbW m₂).mp hm₂
      have hf := hle false; have ht := hle true; simp only [Pi.add_apply] at hf ht; omega
    · intro hm; by_cases hf : 2 ≤ m false
      · exact ⟨mkExp (m false - 2) (m true), (mem_sorbU _).mpr (by simp [mkExp]; omega),
          mkExp 2 0, (mem_sorbW _).mpr (by simp [mkExp]), mkExp_add_le (by omega) (by omega)⟩
      · exact ⟨mkExp (m false) (m true - 2), (mem_sorbU _).mpr (by simp [mkExp]; omega),
          mkExp 0 2, (mem_sorbW _).mpr (by simp [mkExp]), mkExp_add_le (by omega) (by omega)⟩
  induction b with
  | zero => simp
  | succ b ih =>
    calc sorbU ^ a * sorbW ^ (b + 1) = (sorbU ^ a * sorbW ^ b) * sorbW := by ring
      _ = sorbU ^ (a + b - 1) * (sorbU * sorbW) := by
        rw [ih, ← mul_assoc, ← pow_succ, show a + b - 1 + 1 = a + b by omega]
      _ = sorbU ^ (a + (b + 1)) := by
        rw [huw, ← pow_add, show a + b - 1 + 2 = a + (b + 1) by omega]

private lemma sorbW_pow_ne_sorbU_pow {d : ℕ} (hd : 1 ≤ d) : sorbW ^ d ≠ sorbU ^ d := fun h ↦ by
  have hm : mkExp (2 * d - 1) 1 ∈ (sorbU ^ d).carrier :=
    (mem_sorbU_pow d _).mpr (by simp [mkExp]; omega)
  rw [← h, mem_sorbW_pow] at hm; obtain ⟨k, _, hf, ht⟩ := hm; simp [mkExp] at hf ht; omega

private lemma sorb_add_eq_left {p q : SorbSemiring Bool} (h : q ≤ p) : p + q = p := by
  ext m; simp only [SorbSemiring.mem_add]; exact ⟨fun hm ↦ hm.elim id (fun hq ↦ h hq), Or.inl⟩
private lemma sorb_add_eq_right {p q : SorbSemiring Bool} (h : p ≤ q) : p + q = q :=
  (add_comm p q).trans (sorb_add_eq_left h)

private def SorbRel (p₀ p₁ q₀ q₁ : SorbSemiring Bool) : Prop :=
  (p₀ = 0 ∧ p₁ = 0 ∧ q₀ = 0 ∧ q₁ = 0) ∨ (p₀ = 1 ∧ p₁ = 1 ∧ q₀ = 1 ∧ q₁ = 1) ∨
  ∃ d : ℕ, 1 ≤ d ∧ p₀ = sorbU ^ d ∧ p₁ = sorbU ^ d ∧
    ((q₀ = sorbU ^ d ∧ q₁ = sorbU ^ d) ∨ (q₀ = sorbW ^ d ∧ q₁ = sorbU ^ d) ∨
     (q₀ = sorbU ^ d ∧ q₁ = sorbW ^ d))

private lemma sorbRel_add {p₀ p₁ q₀ q₁ p₀' p₁' q₀' q₁' : SorbSemiring Bool}
    (h₁ : SorbRel p₀ p₁ q₀ q₁) (h₂ : SorbRel p₀' p₁' q₀' q₁') :
    SorbRel (p₀ + p₀') (p₁ + p₁') (q₀ + q₀') (q₁ + q₁') := by
  have h1s (p : SorbSemiring Bool) : 1 + p = 1 := sorb_add_eq_left fun _ _ ↦ trivial
  have hs1 (p : SorbSemiring Bool) : p + 1 = 1 := sorb_add_eq_right fun _ _ ↦ trivial
  have hlt {a b : ℕ} (hab : a < b) :
      sorbU ^ b ≤ sorbU ^ a ∧ sorbW ^ b ≤ sorbU ^ a ∧
      sorbU ^ b ≤ sorbW ^ a ∧ sorbW ^ b ≤ sorbW ^ a := by
    have h1 := sorbU_pow_antitone (by omega : a + 1 ≤ b)
    have h2 := sorbU_pow_succ_le_sorbW_pow a
    exact ⟨h1.trans (h2.trans (sorbW_pow_le_sorbU_pow a)),
      (sorbW_pow_le_sorbU_pow b).trans (h1.trans (h2.trans (sorbW_pow_le_sorbU_pow a))),
      h1.trans h2, (sorbW_pow_le_sorbU_pow b).trans (h1.trans h2)⟩
  rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨d₁, hd₁, rfl, rfl, hq₁⟩
  · simpa only [zero_add] using h₂
  · exact Or.inr (Or.inl ⟨h1s _, h1s _, h1s _, h1s _⟩)
  · rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨d₂, hd₂, rfl, rfl, hq₂⟩
    · exact Or.inr (Or.inr ⟨d₁, hd₁, add_zero _, add_zero _, by simpa using hq₁⟩)
    · exact Or.inr (Or.inl ⟨hs1 _, hs1 _, hs1 _, hs1 _⟩)
    · rcases lt_trichotomy d₁ d₂ with h | rfl | h
      · obtain ⟨ha, hb, hc, hd⟩ := hlt h
        refine Or.inr (Or.inr ⟨d₁, hd₁, sorb_add_eq_left ha, sorb_add_eq_left ha, ?_⟩)
        rcases hq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hq₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [sorb_add_eq_left ha, sorb_add_eq_left hb, sorb_add_eq_left hc, sorb_add_eq_left hd]
      · have hself (p : SorbSemiring Bool) : p + p = p := sorb_add_eq_left le_rfl
        have huw := sorb_add_eq_left (sorbW_pow_le_sorbU_pow d₁)
        have hwu := sorb_add_eq_right (sorbW_pow_le_sorbU_pow d₁)
        refine Or.inr (Or.inr ⟨d₁, hd₁, hself _, hself _, ?_⟩)
        rcases hq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hq₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hself, huw, hwu]
      · obtain ⟨ha, hb, hc, hd⟩ := hlt h
        refine Or.inr (Or.inr ⟨d₂, hd₂, sorb_add_eq_right ha, sorb_add_eq_right ha, ?_⟩)
        rcases hq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hq₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [sorb_add_eq_right ha, sorb_add_eq_right hb,
            sorb_add_eq_right hc, sorb_add_eq_right hd]

private lemma sorbRel_mul {p₀ p₁ q₀ q₁ p₀' p₁' q₀' q₁' : SorbSemiring Bool}
    (h₁ : SorbRel p₀ p₁ q₀ q₁) (h₂ : SorbRel p₀' p₁' q₀' q₁') :
    SorbRel (p₀ * p₀') (p₁ * p₁') (q₀ * q₀') (q₁ * q₁') := by
  have hwu {a b : ℕ} (hb : 1 ≤ b) : sorbW ^ a * sorbU ^ b = sorbU ^ (a + b) := by
    rw [mul_comm, sorbU_pow_mul_sorbW_pow hb, add_comm]
  rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨d₁, hd₁, rfl, rfl, hq₁⟩
  · exact Or.inl (by simp)
  · simpa only [one_mul] using h₂
  · rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨d₂, hd₂, rfl, rfl, hq₂⟩
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr ⟨d₁, hd₁, mul_one _, mul_one _, by simpa using hq₁⟩)
    · refine Or.inr (Or.inr ⟨d₁ + d₂, by omega, (pow_add ..).symm, (pow_add ..).symm, ?_⟩)
      rcases hq₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hq₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [← pow_add, sorbU_pow_mul_sorbW_pow hd₁, hwu hd₂]

private lemma sorbBool_counterexample :
    let πA := monPosInterp' ![sorbU, sorbU]; let πB := monPosInterp' ![sorbU, sorbW]
    πA.IsModelDefining ∧ πB.IsModelDefining ∧ ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0 ∧
    Interp.ElemEquivFin πA Fin.elim0 πB Fin.elim0 := by
  have hu0 : sorbU ≠ 0 := fun h ↦
    SorbSemiring.notMem_zero _ (h ▸ (mem_sorbU (mkExp 2 0)).mpr (by simp [mkExp]))
  have hw0 : sorbW ≠ 0 := fun h ↦
    SorbSemiring.notMem_zero _ (h ▸ (mem_sorbW (mkExp 2 0)).mpr (by simp [mkExp]))
  have hwu : sorbW ≠ sorbU := by simpa using sorbW_pow_ne_sorbU_pow le_rfl
  refine ⟨monPosInterp'_isModelDefining fun i ↦ by fin_cases i <;> exact hu0,
    monPosInterp'_isModelDefining fun i ↦ by fin_cases i <;> [exact hu0; exact hw0],
    fun hwin ↦ not_efWin_one_monadic' (monPosInterp' ![sorbU, sorbW])
      (monPosInterp' ![sorbU, sorbU]) 1 (fun y h ↦ by fin_cases y <;> exact hwu h) hwin.symm, ?_⟩
  exact fin2_elemEquivFin_of_invariant sorbU sorbU sorbU sorbW SorbRel
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))
    (Or.inr (Or.inr ⟨1, le_rfl, by simp, by simp, Or.inr (Or.inr ⟨by simp, by simp⟩)⟩))
    (Or.inr (Or.inr ⟨1, le_rfl, by simp, by simp, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩))
    sorbRel_add sorbRel_mul fun h ↦ by
      rcases h with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩ |
        ⟨_, hd, hp0, _, ⟨hq0, _⟩ | ⟨hq0, hq1⟩ | ⟨hq0, hq1⟩⟩
      · exact h1.trans h3.symm
      · exact h1.trans h3.symm
      · exact hp0.trans hq0.symm
      · exact absurd (hq0.symm.trans hq1) (sorbW_pow_ne_sorbU_pow hd)
      · exact absurd (hq1.symm.trans hq0) (sorbW_pow_ne_sorbU_pow hd)

private noncomputable def sorbBoolToSorb {X : Type u} (x₀ x₁ : X) (hne : x₀ ≠ x₁) :
    SorbSemiring Bool →+* SorbSemiring X where
  toFun p := ⟨{m : X → ℕ | (fun b : Bool ↦ if b then m x₁ else m x₀) ∈ p.carrier},
    fun _ _ huv h ↦ p.upper' (fun b ↦ by cases b <;> [exact huv x₀; exact huv x₁]) h⟩
  map_zero' := SorbSemiring.ext rfl; map_one' := SorbSemiring.ext rfl
  map_add' _ _ := SorbSemiring.ext rfl
  map_mul' p q := SorbSemiring.ext <| Set.ext fun m ↦ by
    classical
    simp only [SorbSemiring.mem_mul, Set.mem_ofPred_eq]
    refine ⟨fun ⟨a, ha, b, hb, hle⟩ ↦ ?_, fun ⟨m₁, hm₁, m₂, hm₂, hle⟩ ↦
      ⟨_, hm₁, _, hm₂, fun c ↦ by cases c <;> [exact hle x₀; exact hle x₁]⟩⟩
    refine ⟨fun x ↦ if x = x₀ then a false else if x = x₁ then a true else 0, ?_,
      fun x ↦ if x = x₀ then b false else if x = x₁ then b true else 0, ?_, fun x ↦ ?_⟩
    · convert ha using 1; ext c; cases c <;> simp [hne.symm]
    · convert hb using 1; ext c; cases c <;> simp [hne.symm]
    · dsimp only [Pi.add_apply]; by_cases hx0 : x = x₀
      · subst hx0; simpa using hle false
      · by_cases hx1 : x = x₁
        · subst hx1; simpa [hx0] using hle true
        · simp [hx0, hx1]

private lemma sorbBoolToSorb_injective {X : Type u} (x₀ x₁ : X) (hne : x₀ ≠ x₁) :
    Function.Injective (sorbBoolToSorb x₀ x₁ hne) := by
  classical
  intro p q hpq; ext a
  let m : X → ℕ := fun x ↦ if x = x₀ then a false else if x = x₁ then a true else 0
  have hp : (fun b : Bool ↦ if b then m x₁ else m x₀) = a := by
    ext b; cases b <;> simp [m, hne.symm]
  have hm := congrArg (fun r : SorbSemiring X ↦ m ∈ r.carrier) hpq
  exact eq_iff_iff.mp (by simpa [sorbBoolToSorb, hp] using hm)

private noncomputable def sorbToSorbInf (X : Type u) : SorbSemiring X →+* SorbInfSemiring X where
  toFun p := ⟨{u : X → ℕ∞ | ∃ a ∈ p.carrier, (fun x ↦ (a x : ℕ∞)) ≤ u},
    fun _ _ huv ⟨a, ha, hau⟩ ↦ ⟨a, ha, hau.trans huv⟩⟩
  map_zero' := SorbInfSemiring.ext (by ext; simp)
  map_one' := SorbInfSemiring.ext (by
    ext u; simp only [SorbInfSemiring.mem_one, Set.mem_ofPred_eq, iff_true]
    exact ⟨0, trivial, fun _ ↦ zero_le⟩)
  map_add' p q := SorbInfSemiring.ext (by ext u; simp [SorbInfSemiring.mem_add]; aesop)
  map_mul' p q := SorbInfSemiring.ext <| Set.ext fun u ↦ by
    simp only [SorbInfSemiring.mem_mul, SorbSemiring.mem_mul, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, b, hb, hab⟩, hle⟩
      refine ⟨fun x ↦ (a x : ℕ∞), ⟨a, ha, le_rfl⟩, fun x ↦ (b x : ℕ∞), ⟨b, hb, le_rfl⟩,
        fun x ↦ ?_⟩
      dsimp only [Pi.add_apply]; rw [← Nat.cast_add]; exact (Nat.cast_le.mpr (hab x)).trans (hle x)
    · rintro ⟨m₁, ⟨a, ha, ha1⟩, m₂, ⟨b, hb, hb2⟩, hle⟩
      refine ⟨a + b, ⟨a, ha, b, hb, le_rfl⟩, fun x ↦ ?_⟩
      dsimp only [Pi.add_apply]; rw [Nat.cast_add]; exact (add_le_add (ha1 x) (hb2 x)).trans (hle x)

private lemma sorbToSorbInf_injective (X : Type u) : Function.Injective (sorbToSorbInf X) := by
  intro p q hpq; ext a
  have hiff (r : SorbSemiring X) :
      (fun x ↦ (a x : ℕ∞)) ∈ (sorbToSorbInf X r).carrier ↔ a ∈ r.carrier :=
    ⟨fun ⟨c, hc, hca⟩ ↦ r.upper' (fun x ↦ Nat.cast_le.mp (hca x)) hc, fun ha ↦ ⟨a, ha, le_rfl⟩⟩
  have hm := congrArg (fun r : SorbInfSemiring X ↦ (fun x ↦ (a x : ℕ∞)) ∈ r.carrier) hpq
  rw [hiff, hiff] at hm; exact eq_iff_iff.mp hm

/-- Finite completeness failures on `SorbSemiring X` for `[Nontrivial X]` (`L939–942`, Fig. 1). -/
theorem sorbSemiring_fin_completeness_failures (X : Type u) [Nontrivial X] :
    (∀ {m : ℕ}, 1 ≤ m → ¬ GmCompleteFin (SorbSemiring X) m) ∧
    (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmCompleteFin (SorbSemiring X) n m) ∧
    (∀ {m : ℕ}, 1 ≤ m → ¬ BGmCompleteFin (SorbSemiring X) m) ∧
    ¬ GCompleteFin (SorbSemiring X) := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  obtain ⟨hA0, hB0, hnw0, he0⟩ := sorbBool_counterexample
  exact not_finCompletes_of_inj_elem (sorbBoolToSorb x₀ x₁ hne)
    (sorbBoolToSorb_injective x₀ x₁ hne) _ _ hA0 hB0 hnw0 he0

/-- Finite and infinitary completeness failures on `SorbInfSemiring X` for
`[Fintype X] [Nontrivial X]` (Figure 1). -/
theorem sorbInfSemiring_completeness_failures (X : Type u) [Fintype X] [Nontrivial X] :
    ((∀ {m : ℕ}, 1 ≤ m → ¬ GmCompleteFin (SorbInfSemiring X) m) ∧
     (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmCompleteFin (SorbInfSemiring X) n m) ∧
     (∀ {m : ℕ}, 1 ≤ m → ¬ BGmCompleteFin (SorbInfSemiring X) m) ∧
     ¬ GCompleteFin (SorbInfSemiring X)) ∧
    ((∀ {m : ℕ}, 1 ≤ m → ¬ GmComplete (SorbInfSemiring X) m) ∧
     (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmComplete (SorbInfSemiring X) n m) ∧
     (∀ {m : ℕ}, 1 ≤ m → ¬ BGmComplete (SorbInfSemiring X) m) ∧
     ¬ GComplete (SorbInfSemiring X)) := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  obtain ⟨hA0, hB0, hnw0, he0⟩ := sorbBool_counterexample
  exact not_bothCompletes_of_inj_elem ((sorbToSorbInf X).comp (sorbBoolToSorb x₀ x₁ hne))
    ((sorbToSorbInf_injective X).comp (sorbBoolToSorb_injective x₀ x₁ hne))
    _ _ hA0 hB0 hnw0 he0

private lemma sorb_single_pow {X : Type u} [DecidableEq X] (x₀ : X) (k : ℕ) :
    (SorbSemiring.monom fun x : X ↦ if x = x₀ then 1 else 0) ^ k =
      SorbSemiring.monom fun x : X ↦ if x = x₀ then k else 0 := by
  induction k with
  | zero => ext m; simp [Pi.le_def]
  | succ k ih =>
    ext m; rw [pow_succ, SorbSemiring.mem_mul, ih]; simp only [SorbSemiring.mem_monom]
    refine ⟨fun ⟨m₁, h1, m₂, h2, hle⟩ x ↦ ?_, fun h ↦
      ⟨fun x ↦ if x = x₀ then k else 0, le_rfl, fun x ↦ if x = x₀ then 1 else 0, le_rfl,
        fun x ↦ if hx : x = x₀ then by subst hx; simpa using h x else by simp [hx]⟩⟩
    by_cases hx : x = x₀
    · subst hx; have h1' := h1 x; have h2' := h2 x; have h3 := hle x
      simp only [↓reduceIte, Pi.add_apply] at h1' h2' h3 ⊢; omega
    · simp [hx]

private lemma sorb_rank1_setup {X : Type u} [DecidableEq X] (x₀ : X) :
    let v : SorbSemiring X := SorbSemiring.monom fun x ↦ if x = x₀ then 1 else 0
    let πA := monPosInterp' fun i : Fin 3 ↦ v ^ (![0, 1, 1] i)
    let πB := monPosInterp' fun i : Fin 2 ↦ v ^ (![0, 2] i)
    πA.IsModelDefining ∧ πB.IsModelDefining ∧ ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0 ∧
    Interp.RankEquivFin 1 πA Fin.elim0 πB Fin.elim0 := by
  let v : SorbSemiring X := SorbSemiring.monom fun x ↦ if x = x₀ then 1 else 0
  have hadd (a b : ℕ) : v ^ a + v ^ b = v ^ (min a b) := by
    rw [sorb_single_pow, sorb_single_pow, sorb_single_pow]; ext m
    simp only [SorbSemiring.mem_add, SorbSemiring.mem_monom, Pi.le_def]
    refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | h <;> (have := h x; by_cases hx : x = x₀ <;> simp [hx] at this ⊢; omega)
    · rcases le_total a b with hab | hab
      · left; intro x; have := h x; by_cases hx : x = x₀ <;> simp [hx] at this ⊢; omega
      · right; intro x; have := h x; by_cases hx : x = x₀ <;> simp [hx] at this ⊢; omega
  have hpowx (e i j : ℕ) : (v ^ e) ^ i + (v ^ e) ^ j = (v ^ e) ^ min i j := by
    simp only [← pow_mul, hadd]; congr 1
    rcases le_total i j with h | h
    · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_left e h)]
    · rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.mul_le_mul_left e h)]
  have hne0 (k : ℕ) : v ^ k ≠ 0 := fun h ↦ by
    have hm : (fun x : X ↦ if x = x₀ then k else 0) ∈ (v ^ k).carrier := by
      rw [sorb_single_pow, SorbSemiring.mem_monom]
    rw [h] at hm; exact SorbSemiring.notMem_zero _ hm
  have h11 : (1 : SorbSemiring X) + 1 = 1 := by simpa using hadd 0 0
  refine ⟨monPosInterp'_isModelDefining fun _ ↦ hne0 _,
    monPosInterp'_isModelDefining fun _ ↦ hne0 _,
    not_efWin_one_monadic' _ _ 1 fun y h ↦ ?_,
    rank1_equiv_of_pow_rules _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun a ↦ hpowx _) (fun b ↦ hpowx _)
      (by rw [Fin.sum_univ_three, Fin.sum_univ_two, h11, h11])
      (fun k _ ↦ by
        simp only [monPosInterp'_true, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← pow_mul,
          zero_mul, one_mul]
        change v ^ 0 + v ^ k + v ^ k = v ^ 0 + v ^ (2 * k); simp only [hadd, Nat.zero_min])
      (by
        simp only [monPosInterp'_true, Fin.prod_univ_three, Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, pow_zero, one_mul, pow_one, sq])⟩
  simp only [monPosInterp'_true, Matrix.cons_val_one, Matrix.cons_val_zero] at h
  fin_cases y
  · have hm := congrArg (fun p : SorbSemiring X ↦ (0 : X → ℕ) ∈ p.carrier) h
    rw [sorb_single_pow, sorb_single_pow, SorbSemiring.mem_monom, SorbSemiring.mem_monom] at hm
    have h0 := (hm.mpr fun x ↦ by by_cases hx : x = x₀ <;> simp [hx]) x₀; simp at h0
  · have hm := congrArg (fun p : SorbSemiring X ↦
      (fun x : X ↦ if x = x₀ then 1 else 0) ∈ p.carrier) h
    rw [sorb_single_pow, sorb_single_pow, SorbSemiring.mem_monom, SorbSemiring.mem_monom] at hm
    have h1 := (hm.mp le_rfl) x₀; simp at h1

/-- Rank-1 finite completeness failures on `SorbSemiring X` for `[Nonempty X]` (Figure 1). -/
theorem sorbSemiring_rank1_completeness_failures (X : Type u) [Nonempty X] :
    ¬ GmCompleteFin (SorbSemiring X) 1 ∧
    (∀ {n : ℕ}, 1 ≤ n → ¬ CGmCompleteFin (SorbSemiring X) n 1) ∧
    ¬ BGmCompleteFin (SorbSemiring X) 1 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨hA, hB, hnw, hr⟩ := sorb_rank1_setup x₀
  have hf := not_finCompletes_of_rank' _ _ hA hB hnw
  exact ⟨hf.1 le_rfl hr, fun hn ↦ hf.2.1 hn le_rfl hr, hf.2.2.1 le_rfl hr⟩

/-- Rank-1 finite and infinitary completeness failures on `SorbInfSemiring X` for
`[Fintype X] [Nonempty X]` (Figure 1). -/
theorem sorbInfSemiring_rank1_completeness_failures (X : Type u) [Fintype X] [Nonempty X] :
    ¬ GmCompleteFin (SorbInfSemiring X) 1 ∧
    (∀ {n : ℕ}, 1 ≤ n → ¬ CGmCompleteFin (SorbInfSemiring X) n 1) ∧
    ¬ BGmCompleteFin (SorbInfSemiring X) 1 ∧ ¬ GmComplete (SorbInfSemiring X) 1 ∧
    (∀ {n : ℕ}, 1 ≤ n → ¬ CGmComplete (SorbInfSemiring X) n 1) ∧
    ¬ BGmComplete (SorbInfSemiring X) 1 := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨hA, hB, hnw, hr⟩ := sorb_rank1_setup x₀
  exact not_rank1_of_inj_hom (sorbToSorbInf X) (sorbToSorbInf_injective X) _ _ hA hB hnw hr

end SorbCompleteness

/-! ### Part 5: Figure 1 Soundness failures, `WhySemiring` sharpness, and finite `G`-soundness -/

section Figure1Soundness

private lemma not_soundFin_of_not_isFinNIdempotent {S : Type s} [CommSemiring S]
    (h : ∀ n : ℕ, ¬ IsFinNIdempotent S n) :
    ¬ GmSoundFin S 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin S n 1 :=
  ⟨fun hs ↦ h 1 (isFinNIdempotent_one_iff_isFullyIdempotent.mpr
      (gmSoundFin_one_iff_isFullyIdempotent.mp hs)),
    fun _ hs ↦ h _ (cgmSoundFin_one_iff_isFinNIdempotent.mp hs)⟩

private lemma not_soundBoth_of_not_isFinNIdempotent {S : Type s} [InfinitarySemiring S]
    (h : ∀ n : ℕ, ¬ IsFinNIdempotent S n) :
    (¬ GmSoundFin S 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin S n 1) ∧
    (¬ GmSound S 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSound S n 1) :=
  ⟨not_soundFin_of_not_isFinNIdempotent h,
    fun hs ↦ h 1 (gmSound_one_iff_isInfNIdempotent_one.mp hs).isFinNIdempotent,
    fun _ hs ↦ h _ (cgmSound_one_iff_isInfNIdempotent.mp hs).isFinNIdempotent⟩

private lemma not_isFinNIdempotent_of_inj_hom {S : Type s} {T : Type t} [Semiring S]
    [Semiring T] (f : S →+* T) (hf : Function.Injective f) {n : ℕ}
    (h : ¬ IsFinNIdempotent S n) : ¬ IsFinNIdempotent T n := fun hs ↦ h <| by
  rw [isFinNIdempotent_iff] at hs ⊢; intro a k l hk hl
  obtain ⟨h1, h2⟩ := hs (f a) hk hl
  exact ⟨hf (by simpa only [map_nsmul] using h1), hf (by simpa only [map_pow] using h2)⟩

private lemma not_isFinNIdempotent_nat (n : ℕ) : ¬ IsFinNIdempotent ℕ n := fun h ↦ by
  have h1 := ((isFinNIdempotent_iff.mp h) (1 : ℕ) le_rfl (Nat.le_succ n)).1; simp at h1

private lemma not_isFinNIdempotent_trop (n : ℕ) : ¬ IsFinNIdempotent TropSemiring n := fun h ↦ by
  have h2 := congrArg TropSemiring.cost
    ((isFinNIdempotent_iff.mp h) (⟨1⟩ : TropSemiring) le_rfl (Nat.le_succ n)).2
  simp only [trop_pow_cost, mul_one] at h2
  exact Nat.succ_ne_self n (Nat.cast_injective h2.symm)

private lemma not_isFinNIdempotent_doubt (n : ℕ) : ¬ IsFinNIdempotent DoubtSemiring n := fun h ↦ by
  let a : DoubtSemiring := ⟨1 / ((n : ℝ) + 2), by positivity, by
    rw [div_le_one (by positivity)]; linarith⟩
  have hpow : ∀ k : ℕ, k ≤ n + 1 → (a ^ k).val = (k : ℝ) / ((n : ℝ) + 2) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, DoubtSemiring.mul_val, ih (by omega)]
      have hle : (k : ℝ) / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 2) ≤ 1 := by
        rw [← add_div, div_le_one (by positivity)]
        have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
        linarith
      rw [min_eq_left hle, ← add_div]; push_cast; rfl
  have h2 := congrArg DoubtSemiring.val ((isFinNIdempotent_iff.mp h) a le_rfl (Nat.le_succ n)).2
  rw [hpow n (by omega), hpow (n + 1) le_rfl] at h2
  have h2' := (div_left_inj₀ (by positivity : ((n : ℝ) + 2) ≠ 0)).mp h2; push_cast at h2'; linarith

private lemma not_isFinNIdempotent_boolPoly (X : Type u) [Nonempty X] (n : ℕ) :
    ¬ IsFinNIdempotent (BoolPolySemiring X) n := fun h ↦ by
  obtain ⟨x₀⟩ := ‹Nonempty X›; let a : BoolPolySemiring X := ⟨{Finsupp.single x₀ 1}⟩
  have hpow : ∀ k : ℕ, (a ^ k).monoms = {Finsupp.single x₀ k} := fun k ↦ by
    induction k with
    | zero => ext m; simp
    | succ k ih =>
      ext m; rw [pow_succ, BoolPolySemiring.mem_mul, ih]
      simp only [a, Finset.mem_singleton, exists_eq_left, ← Finsupp.single_add, eq_comm]
  have h2 := congrArg (fun p : BoolPolySemiring X ↦ Finsupp.single x₀ n ∈ p.monoms)
    ((isFinNIdempotent_iff.mp h) a le_rfl (Nat.le_succ n)).2
  rw [hpow n, hpow (n + 1), Finset.mem_singleton, Finset.mem_singleton] at h2
  exact (fun heq ↦ by have := congrFun (congrArg DFunLike.coe heq) x₀; simp at this) (h2.mp rfl)

private lemma not_isFinNIdempotent_sorb (X : Type u) [Nonempty X] (n : ℕ) :
    ¬ IsFinNIdempotent (SorbSemiring X) n := fun h ↦ by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›; let e (k : ℕ) : X → ℕ := fun x ↦ if x = x₀ then k else 0
  have h2 := congrArg (fun p : SorbSemiring X ↦ e n ∈ p.carrier)
    ((isFinNIdempotent_iff.mp h) (SorbSemiring.monom (e 1)) le_rfl (Nat.le_succ n)).2
  rw [sorb_single_pow, sorb_single_pow, SorbSemiring.mem_monom, SorbSemiring.mem_monom] at h2
  have hle := (h2.mp le_rfl) x₀; simp [e] at hle

/-- Finitary soundness failures of `G_1` and `CG_1^n` (`1 ≤ n`) on `ℕ` (Figure 1). -/
theorem nat_soundness_failures :
    ¬ GmSoundFin ℕ 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin ℕ n 1 :=
  ⟨not_gmSoundFin_nat_one, (not_soundFin_of_not_isFinNIdempotent not_isFinNIdempotent_nat).2⟩

/-- Finite and infinitary soundness failures of `G_1` and `CG_1^n` (`1 ≤ n`) on `ℕ∞`. -/
theorem enat_soundness_failures :
    (¬ GmSoundFin ℕ∞ 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin ℕ∞ n 1) ∧
    (¬ GmSound ℕ∞ 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSound ℕ∞ n 1) :=
  not_soundBoth_of_not_isFinNIdempotent fun n ↦
    not_isFinNIdempotent_of_inj_hom (Nat.castRingHom ℕ∞) Nat.cast_injective
      (not_isFinNIdempotent_nat n)

/-- Finite and infinitary soundness failures of `G_1` and `CG_1^n` (`1 ≤ n`) on `TropSemiring`. -/
theorem tropSemiring_soundness_failures :
    (¬ GmSoundFin TropSemiring 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin TropSemiring n 1) ∧
    (¬ GmSound TropSemiring 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSound TropSemiring n 1) :=
  not_soundBoth_of_not_isFinNIdempotent not_isFinNIdempotent_trop

/-- Finite and infinitary soundness failures on `ViterbiSemiring` (`G_1`, `CG_1^n`). -/
theorem viterbiSemiring_soundness_failures :
    (¬ GmSoundFin ViterbiSemiring 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin ViterbiSemiring n 1) ∧
    (¬ GmSound ViterbiSemiring 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSound ViterbiSemiring n 1) :=
  not_soundBoth_of_not_isFinNIdempotent fun n ↦
    not_isFinNIdempotent_of_inj_hom viterbiTropRingEquiv.symm.toRingHom
      viterbiTropRingEquiv.symm.injective (not_isFinNIdempotent_trop n)

/-- Finite and infinitary soundness failures of `G_1` and `CG_1^n` (`1 ≤ n`) on `DoubtSemiring`. -/
theorem doubtSemiring_soundness_failures :
    (¬ GmSoundFin DoubtSemiring 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin DoubtSemiring n 1) ∧
    (¬ GmSound DoubtSemiring 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSound DoubtSemiring n 1) :=
  not_soundBoth_of_not_isFinNIdempotent not_isFinNIdempotent_doubt

/-- Finite and infinitary soundness failures of `G_1` and `CG_1^n` (`1 ≤ n`) on
`LukasiewiczSemiring`. -/
theorem lukasiewiczSemiring_soundness_failures :
    (¬ GmSoundFin LukasiewiczSemiring 1 ∧
      ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin LukasiewiczSemiring n 1) ∧
    (¬ GmSound LukasiewiczSemiring 1 ∧
      ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSound LukasiewiczSemiring n 1) :=
  not_soundBoth_of_not_isFinNIdempotent fun n ↦
    not_isFinNIdempotent_of_inj_hom lukasiewiczDoubtRingEquiv.symm.toRingHom
      lukasiewiczDoubtRingEquiv.symm.injective (not_isFinNIdempotent_doubt n)

/-- Finitary soundness failures of `G_1` and `CG_1^n` (`1 ≤ n`) on `NatPolySemiring X`. -/
theorem natPolySemiring_soundness_failures (X : Type u) :
    ¬ GmSoundFin (NatPolySemiring X) 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin (NatPolySemiring X) n 1 :=
  not_soundFin_of_not_isFinNIdempotent fun n ↦
    not_isFinNIdempotent_of_inj_hom (NatPolySemiring.C (X := X))
      (fun _ _ h ↦ by
        have := congrArg (NatPolySemiring.evalHom fun _ : X ↦ 0) h
        simpa [NatPolySemiring.evalHom_C] using this) (not_isFinNIdempotent_nat n)

/-- Finitary soundness failures on `BoolPolySemiring X` for `[Nonempty X]`. -/
theorem boolPolySemiring_soundness_failures (X : Type u) [Nonempty X] :
    ¬ GmSoundFin (BoolPolySemiring X) 1 ∧
    ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin (BoolPolySemiring X) n 1 :=
  not_soundFin_of_not_isFinNIdempotent (not_isFinNIdempotent_boolPoly X)

/-- Finitary soundness failures on `SorbSemiring X` for `[Nonempty X]`. -/
theorem sorbSemiring_soundness_failures (X : Type u) [Nonempty X] :
    ¬ GmSoundFin (SorbSemiring X) 1 ∧ ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin (SorbSemiring X) n 1 :=
  not_soundFin_of_not_isFinNIdempotent (not_isFinNIdempotent_sorb X)

/-- Finite and infinitary soundness failures on `SorbInfSemiring X` for
`[Fintype X] [Nonempty X]`. -/
theorem sorbInfSemiring_soundness_failures (X : Type u) [Fintype X] [Nonempty X] :
    (¬ GmSoundFin (SorbInfSemiring X) 1 ∧
      ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSoundFin (SorbInfSemiring X) n 1) ∧
    (¬ GmSound (SorbInfSemiring X) 1 ∧
      ∀ {n : ℕ}, 1 ≤ n → ¬ CGmSound (SorbInfSemiring X) n 1) :=
  not_soundBoth_of_not_isFinNIdempotent fun n ↦
    not_isFinNIdempotent_of_inj_hom (sorbToSorbInf X) (sorbToSorbInf_injective X)
      (not_isFinNIdempotent_sorb X n)

/-- For `[Nontrivial X]`, `G_1` and `CG_1^1` are unsound on `WhySemiring X` (Figure 1). -/
theorem whySemiring_soundness_failures_nontrivial (X : Type u) [Nontrivial X] :
    ¬ GmSoundFin (WhySemiring X) 1 ∧ ¬ CGmSoundFin (WhySemiring X) 1 1 :=
  ⟨fun hs ↦ WhySemiring.not_isFullyIdempotent_of_nontrivial
      (gmSoundFin_one_iff_isFullyIdempotent.mp hs),
    fun hs ↦ WhySemiring.not_isFullyIdempotent_of_nontrivial
      (isFinNIdempotent_one_iff_isFullyIdempotent.mp (cgmSoundFin_one_iff_isFinNIdempotent.mp hs))⟩

/-- Sharp threshold failure for `WhySemiring X`: whenever `n < Fintype.card X`, `CG_1^n` is
unsound on `WhySemiring X` (both finitary and infinitary, `BrinkeGraedelMrkonjic.tex` L807–833). -/
theorem not_cgmSound_whySemiring_of_lt_card (X : Type u) [Fintype X] {n : ℕ}
    (hlt : n < Fintype.card X) :
    ¬ CGmSoundFin (WhySemiring X) n 1 ∧ ¬ CGmSound (WhySemiring X) n 1 := by
  classical
  have hnot : ¬ IsFinNIdempotent (WhySemiring X) n := fun hidem ↦ by
    let a : WhySemiring X := ∑ x : X, WhySemiring.var x
    have ha_mem (s : Finset X) : s ∈ a.sets ↔ ∃ x : X, s = {x} := by
      suffices ∀ (A : Finset X), s ∈ (∑ x ∈ A, WhySemiring.var x).sets ↔ ∃ x ∈ A, s = {x} by
        simpa using this Finset.univ
      intro A; induction A using Finset.induction_on with
      | empty => simp
      | insert x A hx ih => simp [Finset.sum_insert hx, ih]
    have hpow_card : ∀ k : ℕ, ∀ s ∈ (a ^ k).sets, s.card ≤ k := fun k ↦ by
      induction k with
      | zero => intro s hs; simp at hs; simp [hs]
      | succ k ih =>
        intro s hs; rw [pow_succ, WhySemiring.mem_mul_union] at hs
        obtain ⟨u, hu, v, hv, rfl⟩ := hs; obtain ⟨x, rfl⟩ := (ha_mem v).mp hv
        exact (Finset.card_union_le u {x}).trans (by simpa using Nat.add_le_add_right (ih u hu) 1)
    have hpow_sub : ∀ (A : Finset X), A ∈ (a ^ A.card).sets := fun A ↦ by
      induction A using Finset.induction_on with
      | empty => simp
      | insert x A hx ih =>
        rw [Finset.card_insert_of_notMem hx, pow_succ, WhySemiring.mem_mul_union]
        exact ⟨A, ih, {x}, (ha_mem _).mpr ⟨x, rfl⟩, by ext y; simp⟩
    have h2 := ((isFinNIdempotent_iff.mp hidem) a le_rfl hlt.le).2
    have huniv : (Finset.univ : Finset X) ∈ (a ^ n).sets := by
      rw [h2]; simpa using hpow_sub Finset.univ
    have hle := hpow_card n Finset.univ huniv; simp only [Finset.card_univ] at hle; omega
  exact ⟨fun hs ↦ hnot (cgmSoundFin_one_iff_isFinNIdempotent.mp hs),
    fun hs ↦ hnot (cgmSound_one_iff_isInfNIdempotent.mp hs).isFinNIdempotent⟩

/-- Sharp positive soundness of `CG_m^n` on `WhySemiring X` for all `max (Fintype.card X) 1 ≤ n`
(`BrinkeGraedelMrkonjic.tex` Figure 1, `thm-soundCGm`). -/
theorem cgmSound_whySemiring (X : Type u) [Fintype X] {n : ℕ}
    (hn : max (Fintype.card X) 1 ≤ n) (m : ℕ) :
    CGmSound (WhySemiring X) n m ∧ CGmSoundFin (WhySemiring X) n m := by
  have hinf : IsInfNIdempotent (WhySemiring X) n := by
    rw [isInfNIdempotent_def]; intro a k l hk hl
    have hn' : ((max (Fintype.card X) 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := Nat.cast_le.mpr hn
    exact (isInfNIdempotent_def (WhySemiring X) (max (Fintype.card X) 1) ▸
      isInfNIdempotent_whySemiring X) a (hn'.trans hk) (hn'.trans hl)
  exact ⟨forall_cgmSound_iff_isInfNIdempotent.mpr hinf m,
    forall_cgmSoundFin_iff_isFinNIdempotent.mpr hinf.isFinNIdempotent m⟩

/-- Finite soundness of `G` for `≡` on `ℕ` (`BrinkeGraedelMrkonjic.tex` Figure 1, L435). -/
theorem gSoundFin_nat : GSoundFin ℕ := gSoundFin ℕ
/-- Finite soundness of `G` for `≡` on `ℕ[X]` (`BrinkeGraedelMrkonjic.tex` Figure 1, L506). -/
theorem gSoundFin_natPolySemiring (X : Type u) : GSoundFin (NatPolySemiring X) :=
  gSoundFin (NatPolySemiring X)
/-- Finite soundness of `G` for `≡` on `𝔹[X]` (`BrinkeGraedelMrkonjic.tex` Figure 1, L505). -/
theorem gSoundFin_boolPolySemiring (X : Type u) : GSoundFin (BoolPolySemiring X) :=
  gSoundFin (BoolPolySemiring X)
/-- Finite soundness of `G` for `≡` on `𝕊[X]` (`BrinkeGraedelMrkonjic.tex` Figure 1, L505). -/
theorem gSoundFin_sorbSemiring (X : Type u) : GSoundFin (SorbSemiring X) :=
  gSoundFin (SorbSemiring X)

end Figure1Soundness

end Papers.arxiv_2308_04910
