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

public import Papers.arxiv_2308_04910.BijectionCompleteness
public import Papers.arxiv_2308_04910.CompletenessFinite
public import Papers.arxiv_2308_04910.Games
public import Papers.arxiv_2308_04910.ProvenanceSemirings
public import Papers.arxiv_2308_04910.Semirings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Completeness and Incompleteness of the Unrestricted Game `G`

Formalization of Section 4.3 of Brinke, Grädel, and Mrkonjić, *Ehrenfeucht–Fraïssé Games in
Semiring Semantics* (`arXiv:2308.04910v1`), proved under standard Lean axioms:

* **Finite completeness of `G`**: `GCompleteFin` holds on `TropSemiring`, `ViterbiSemiring`, `ℕ`,
  and `NatPolySemiring X`, via finite rigidity of `TropSemiring`
  (`elemEquivFin_implies_isomorphic_trop`), the isomorphism `𝕍 ≅ 𝕋`, and `bgmCompleteFin`.
* **Infinitary incompleteness on `𝕋` and `𝕍`** (`thm-complVG`): explicit model-defining
  `TropSemiring`-interpretations `complVGInterpA` and `complVGInterpB` on `ℕ` over `monadicLang`
  with `ElemEquiv` and `¬ EFWin 1`, refuting `GComplete`, `GmComplete`, `CGmComplete`, and
  `BGmComplete` on `TropSemiring` and `ViterbiSemiring`.
* **Infinitary `ℕ∞` criterion, nullary-relation erratum, and Corollary `cor-complNinf`**:
  - `InfinitarySemiring NatTrunc2` and `enatToNatTrunc2InfHom : InfinitaryHom ℕ∞ NatTrunc2`.
  - **Source erratum**: Proposition `prop-complNinf` as stated omits agreement on nullary literals
    (or absence of nullary relation symbols). We prove a model-defining counterexample
    (`prop_complNinf_erratum_counterexample`) and the sharp repaired criterion
    (`prop_complNinf_of_nullary_eq`, `prop_complNinf`).
  - Corollary `cor-complNinf` over `monadicLang`, failure of `GComplete`/`GmComplete`/`CGmComplete`/
    `BGmComplete` on `ℕ∞`, and propagation along any injective `InfinitaryHom ℕ∞ S`.
-/

public section

namespace Papers.arxiv_2308_04910

open FirstOrder Finset
open scoped ENNReal NNReal

universe u v w w' s t

private lemma lit_map_mk {L : Language.{u, v}} {A B : Type*} (σ : A → B) (l : InstLiteral L A) :
    l.map σ = ⟨l.arity, l.rel, l.pos, σ ∘ l.args⟩ := rfl

private lemma lit_neg_mk {L : Language.{u, v}} {A : Type*} (l : InstLiteral L A) :
    l.neg = ⟨l.arity, l.rel, !l.pos, l.args⟩ := rfl

private lemma comp_snoc {A B : Type*} {n : ℕ} (f : A → B) (a : Fin n → A) (x : A) :
    f ∘ Fin.snoc a x = Fin.snoc (f ∘ a) (f x) :=
  funext fun i ↦ by cases i using Fin.lastCases <;> simp

private lemma iso_efWin {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    {πA : Interp L A S} {πB : Interp L B S} (σ : Interp.Iso πA πB) :
    ∀ (m : ℕ) {k : ℕ} (a : Fin k → A), EFWin m πA a πB (σ.equiv ∘ a)
  | 0, _, a => (efWin_zero _ _ _ _).mpr <| Interp.localIso_iff.mpr
      ⟨fun i j ↦ σ.equiv.injective.eq_iff.symm, fun l ↦ by
        simpa [InstLiteral.map_comp] using σ.map_lit' (l.map a)⟩
  | m + 1, _, a => (efWin_succ m _ _ _ _).mpr
      ⟨(efWin_zero _ _ _ _).mp (iso_efWin σ 0 a),
        fun x ↦ ⟨σ.equiv x, comp_snoc σ.equiv a x ▸ iso_efWin σ m (Fin.snoc a x)⟩,
        fun y ↦ ⟨σ.equiv.symm y, by
          have h := iso_efWin σ m (Fin.snoc a (σ.equiv.symm y))
          rwa [comp_snoc σ.equiv a (σ.equiv.symm y), σ.equiv.apply_symm_apply] at h⟩⟩

/-- Isomorphic interpretations admit a Duplicator winning strategy in the unrestricted game `G`. -/
theorem Interp.Isomorphic.efUnrestrictedWin {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {S : Type s} {πA : Interp L A S} {πB : Interp L B S} (h : Interp.Isomorphic πA πB) :
    EFUnrestrictedWin πA Fin.elim0 πB Fin.elim0 := by
  obtain ⟨σ⟩ := Interp.isomorphic_iff.mp h
  refine efUnrestrictedWin_iff.mpr fun m ↦ ?_
  have hw := iso_efWin σ m (Fin.elim0 : Fin 0 → A)
  rwa [show (σ.equiv ∘ (Fin.elim0 : Fin 0 → A)) = Fin.elim0 from funext fun i ↦ i.elim0] at hw

private def idInfHom (S : Type s) [InfinitarySemiring S] : InfinitaryHom S S where
  toRingHom := RingHom.id S
  map_isum_carrier' _ := rfl
  map_iprod_carrier' _ := rfl

private lemma idInfHom_injective (S : Type s) [InfinitarySemiring S] :
    Function.Injective (idInfHom S) := fun _ _ h ↦ by
  rw [← InfinitaryHom.coe_toRingHom, ← InfinitaryHom.coe_toRingHom] at h; exact h

private lemma not_infCompletes_of_injective_hom {L : Language.{0, 0}} [L.IsRelational]
    [Finite (Σ k, L.Relations k)] {A B : Type} [Nonempty A] [Nonempty B]
    {S : Type t} {T : Type s} [InfinitarySemiring S] [InfinitarySemiring T]
    (h : InfinitaryHom S T) (hinj : Function.Injective h)
    {πA : Interp L A S} {πB : Interp L B S}
    (hA : πA.IsModelDefining) (hB : πB.IsModelDefining)
    (heq : Interp.ElemEquiv πA Fin.elim0 πB Fin.elim0)
    (hno : ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0) :
    ¬ GComplete T ∧ (∀ {m : ℕ}, 1 ≤ m → ¬ GmComplete T m) ∧
      (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmComplete T n m) ∧
      (∀ {m : ℕ}, 1 ≤ m → ¬ BGmComplete T m) := by
  let πA' : Interp L (ULift.{s} A) T := ⟨fun l ↦ h (πA (l.map Equiv.ulift))⟩
  let πB' : Interp L (ULift.{s} B) T := ⟨fun l ↦ h (πB (l.map Equiv.ulift))⟩
  have h0 {x : S} : h x = 0 ↔ x = 0 := ⟨fun hx ↦ hinj (hx.trans h.map_zero.symm),
    fun hx ↦ hx ▸ h.map_zero⟩
  have hmd {C : Type} {π : Interp L C S} (hm : π.IsModelDefining) :
      (⟨fun l ↦ h (π (l.map Equiv.ulift))⟩ : Interp L (ULift.{s} C) T).IsModelDefining :=
    Interp.isModelDefining_iff.mpr fun l ↦ by
      simp only [Interp.mk_apply, InstLiteral.map_neg, ne_eq, h0]
      exact (Interp.isModelDefining_iff.mp hm) (l.map Equiv.ulift)
  have hA' := hmd hA; have hB' := hmd hB
  let hisoA : Interp.Iso πA' (πA.mapVal h) :=
    ⟨Equiv.ulift, fun _ ↦ (Interp.mapVal_apply _ _ _).symm⟩
  let hisoB : Interp.Iso πB' (πB.mapVal h) :=
    ⟨Equiv.ulift, fun _ ↦ (Interp.mapVal_apply _ _ _).symm⟩
  have h0A : (Equiv.ulift ∘ (Fin.elim0 : Fin 0 → ULift.{s} A)) = Fin.elim0 :=
    funext fun i ↦ i.elim0
  have h0B : (Equiv.ulift ∘ (Fin.elim0 : Fin 0 → ULift.{s} B)) = Fin.elim0 :=
    funext fun i ↦ i.elim0
  have heq' : Interp.ElemEquiv πA' Fin.elim0 πB' Fin.elim0 := by
    rw [Interp.elemEquiv_def]; intro φ
    rw [hisoA.eval_eq, hisoB.eval_eq]; dsimp only [hisoA, hisoB]
    rw [h0A, h0B, ← Interp.eval_comp h, ← Interp.eval_comp h,
      (Interp.elemEquiv_def _ _ _ _).mp heq φ]
  have hno' : ¬ EFWin 1 πA' Fin.elim0 πB' Fin.elim0 := fun hw ↦ hno <| by
    have hloc {k : ℕ} {a : Fin k → ULift.{s} A} {b : Fin k → ULift.{s} B}
        (hl : Interp.LocalIso πA' a πB' b) :
        Interp.LocalIso πA (Equiv.ulift ∘ a) πB (Equiv.ulift ∘ b) := by
      obtain ⟨h1, h2⟩ := Interp.localIso_iff.mp hl
      refine Interp.localIso_iff.mpr ⟨fun i j ↦ by
        simpa [Equiv.ulift.injective.eq_iff] using h1 i j, fun l ↦ hinj ?_⟩
      simpa [πA', πB', InstLiteral.map_comp] using h2 l
    obtain ⟨h0w, hf, hb⟩ := (efWin_succ 0 _ _ _ _).mp hw
    refine (efWin_succ 0 _ _ _ _).mpr ⟨?_, fun x ↦ ?_, fun y ↦ ?_⟩
    · have hl := hloc h0w; rwa [h0A, h0B] at hl
    · obtain ⟨y', hy'⟩ := hf (ULift.up x); refine ⟨y'.down, (efWin_zero _ _ _ _).mpr ?_⟩
      have hl := hloc ((efWin_zero _ _ _ _).mp hy'); rwa [comp_snoc, comp_snoc, h0A, h0B] at hl
    · obtain ⟨x', hx'⟩ := hb (ULift.up y); refine ⟨x'.down, (efWin_zero _ _ _ _).mpr ?_⟩
      have hl := hloc ((efWin_zero _ _ _ _).mp hx'); rwa [comp_snoc, comp_snoc, h0A, h0B] at hl
  have hreq (m : ℕ) : Interp.RankEquiv m πA' Fin.elim0 πB' Fin.elim0 :=
    (Interp.elemEquiv_iff_forall_rankEquiv.mp heq') m
  refine ⟨fun hc ↦ hno' ((efUnrestrictedWin_iff.mp (hc πA' πB' hA' hB' heq')) 1),
    fun hm hc ↦ hno' ((hc πA' πB' hA' hB' (hreq _)).mono hm),
    fun hn hm hc ↦ hno' (((hc πA' πB' hA' hB' (hreq _)).efWin hn).mono hm),
    fun hm hc ↦ hno' ((hc πA' πB' hA' hB' (hreq _)).efWin.mono hm)⟩

/-! ### Part 1: Finite Completeness of `G` on `𝕋`, `𝕍`, `ℕ`, and `ℕ[X]` -/

section TropFiniteRigidity

private lemma sum_trop_cost {ι : Type*} (s : Finset ι) (f : ι → TropSemiring) :
    (∑ i ∈ s, f i).cost = s.inf (fun i ↦ (f i).cost) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, TropSemiring.add_cost, Finset.inf_insert, ih]

private lemma prod_trop_cost {ι : Type*} (s : Finset ι) (f : ι → TropSemiring) :
    (∏ i ∈ s, f i).cost = ∑ i ∈ s, (f i).cost := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, TropSemiring.mul_cost, Finset.sum_insert ha, ih]

private lemma ennreal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0) :
    ((∑ i ∈ s, f i : ℝ≥0) : ℝ≥0∞) = ∑ i ∈ s, (f i : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ENNReal.coe_add, ih]

section FormulaBuilders
variable {L : Language.{u, v}}

private def nnfConjFin {n : ℕ} : ∀ {m : ℕ}, (Fin m → NNFFormula L n) → NNFFormula L n
  | 0, _ => .verum
  | _ + 1, f => .conj (f 0) (nnfConjFin (f ∘ Fin.succ))

private def nnfPow {n : ℕ} (φ : NNFFormula L n) (c : ℕ) : NNFFormula L n :=
  nnfConjFin (fun _ : Fin c ↦ φ)

private def nnfEx : ∀ (m : ℕ), NNFFormula L m → NNFFormula L 0
  | 0, φ => φ
  | m + 1, φ => nnfEx m (.ex φ)

private lemma evalFin_nnfConjFin {A : Type w} [Fintype A] {S : Type s} [CommSemiring S]
    (π : Interp L A S) {n : ℕ} : ∀ {m : ℕ} (f : Fin m → NNFFormula L n) (a : Fin n → A),
      π.evalFin (nnfConjFin f) a = ∏ i : Fin m, π.evalFin (f i) a
  | 0, _, _ => by simp [nnfConjFin]
  | _ + 1, f, a => by simp [nnfConjFin, Fin.prod_univ_succ, evalFin_nnfConjFin]

private lemma evalFin_nnfPow_trop_cost {A : Type w} [Fintype A] (π : Interp L A TropSemiring)
    {n : ℕ} (φ : NNFFormula L n) (c : ℕ) (a : Fin n → A) :
    (π.evalFin (nnfPow φ c) a).cost = (c : ℝ≥0∞) * (π.evalFin φ a).cost := by
  rw [nnfPow, evalFin_nnfConjFin, prod_trop_cost, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

private def snocEquiv (A : Type w) (m : ℕ) : (Fin m → A) × A ≃ (Fin (m + 1) → A) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last m))
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv f := Fin.snoc_init_self f

private lemma evalFin_nnfEx {A : Type w} [Fintype A] {S : Type s} [CommSemiring S]
    (π : Interp L A S) : ∀ (m : ℕ) (φ : NNFFormula L m),
      π.evalFin (nnfEx m φ) Fin.elim0 = ∑ a : Fin m → A, π.evalFin φ a
  | 0, φ => by
    rw [nnfEx, Fintype.sum_unique]; exact congrArg (π.evalFin φ) (funext fun i ↦ i.elim0)
  | m + 1, φ => by
    rw [nnfEx, evalFin_nnfEx π m (.ex φ)]
    simp only [Interp.evalFin_ex]; rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (snocEquiv A m) _ _ fun _ ↦ by simp [snocEquiv]

private noncomputable def allNeFormula (k : ℕ) : NNFFormula L k :=
  nnfConjFin fun p : Fin (k * k) ↦
    let ij := finProdFinEquiv.symm p
    if ij.1 = ij.2 then .verum else .ne ij.1 ij.2

private lemma evalFin_allNeFormula_trop_cost_inj {A : Type w} [Fintype A]
    (π : Interp L A TropSemiring) {k : ℕ} {a : Fin k → A} (hinj : Function.Injective a) :
    (π.evalFin (allNeFormula (L := L) k) a).cost = 0 := by
  classical
  rw [allNeFormula, evalFin_nnfConjFin, prod_trop_cost]
  refine Finset.sum_eq_zero fun p _ ↦ ?_; dsimp only; split_ifs with h; · simp
  · rw [Interp.evalFin_ne]; split_ifs with hne; · rfl
    · exact absurd (fun he ↦ h (hinj he)) hne

private lemma evalFin_allNeFormula_trop_cost_not_inj {A : Type w} [Fintype A]
    (π : Interp L A TropSemiring) {k : ℕ} {a : Fin k → A} (hno : ¬ Function.Injective a) :
    (π.evalFin (allNeFormula (L := L) k) a).cost = ⊤ := by
  classical
  rw [allNeFormula, evalFin_nnfConjFin, prod_trop_cost]
  have hex : ∃ i j : Fin k, a i = a j ∧ i ≠ j := by
    by_contra h; push Not at h; exact hno fun _ _ he ↦ h _ _ he
  obtain ⟨i, j, hij, hne⟩ := hex
  refine eq_top_iff.mpr (le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le)
    (Finset.mem_univ (finProdFinEquiv (i, j)))))
  simp only [Equiv.symm_apply_apply, hne, ↓reduceIte, Interp.evalFin_ne]
  split_ifs with hne'; · exact absurd hij hne'
  · exact le_rfl

private lemma evalFin_distinctSentence_trop_cost {A : Type w} [Fintype A]
    (π : Interp L A TropSemiring) (k : ℕ) :
    (π.evalFin (nnfEx k (allNeFormula (L := L) k)) Fin.elim0).cost = 0 ↔ k ≤ Fintype.card A := by
  classical
  rw [evalFin_nnfEx, sum_trop_cost]; constructor
  · intro h0
    have hex : ∃ a : Fin k → A, Function.Injective a := by
      by_contra hno; push Not at hno
      have htop : (Finset.univ.inf fun a : Fin k → A ↦ (π.evalFin (allNeFormula k) a).cost) = ⊤ :=
        top_unique (Finset.le_inf fun a _ ↦
          le_of_eq (evalFin_allNeFormula_trop_cost_not_inj π (hno a)).symm)
      exact ENNReal.top_ne_zero (htop.symm.trans h0)
    obtain ⟨a, ha⟩ := hex; simpa using Fintype.card_le_of_injective a ha
  · intro hle
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hle :
      Fintype.card (Fin k) ≤ Fintype.card A)
    exact le_antisymm ((Finset.inf_le (Finset.mem_univ (e : Fin k → A))).trans_eq
      (evalFin_allNeFormula_trop_cost_inj π e.injective)) zero_le

private noncomputable def minLinSentence (k M : ℕ)
    (litEnum : Fin M ≃ InstLiteral L (Fin k)) (c : Fin M → ℕ) : NNFFormula L 0 :=
  nnfEx k (.conj (allNeFormula k) (nnfConjFin fun j : Fin M ↦ nnfPow (.lit (litEnum j)) (c j)))

private lemma evalFin_minLinSentence_trop_cost {A : Type w} [Fintype A]
    (π : Interp L A TropSemiring) {k : ℕ} (hk : Fintype.card A = k) (M : ℕ)
    (litEnum : Fin M ≃ InstLiteral L (Fin k)) (c : Fin M → ℕ) :
    (π.evalFin (minLinSentence k M litEnum c) Fin.elim0).cost =
      ⨅ σ : Fin k ≃ A, ∑ j : Fin M, (c j : ℝ≥0∞) * (π ((litEnum j).map σ)).cost := by
  classical
  rw [minLinSentence, evalFin_nnfEx, sum_trop_cost]
  apply le_antisymm
  · refine le_iInf fun σ ↦ (Finset.inf_le (Finset.mem_univ (σ : Fin k → A))).trans_eq ?_
    rw [Interp.evalFin_conj, TropSemiring.mul_cost,
      evalFin_allNeFormula_trop_cost_inj π σ.injective, zero_add, evalFin_nnfConjFin,
      prod_trop_cost]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [evalFin_nnfPow_trop_cost, Interp.evalFin_lit]
  · refine Finset.le_inf fun x _ ↦ ?_
    rw [Interp.evalFin_conj, TropSemiring.mul_cost]
    by_cases hx : Function.Injective x
    · rw [evalFin_allNeFormula_trop_cost_inj π hx, zero_add, evalFin_nnfConjFin, prod_trop_cost]
      let σ : Fin k ≃ A := Equiv.ofBijective x
        ((Fintype.bijective_iff_injective_and_card x).mpr ⟨hx, by simp [hk]⟩)
      refine (iInf_le _ σ).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [evalFin_nnfPow_trop_cost, Interp.evalFin_lit]; rfl
    · rw [evalFin_allNeFormula_trop_cost_not_inj π hx, top_add]; exact le_top

end FormulaBuilders

private lemma exists_nat_weights_inj {M : ℕ} (S : Finset (Fin M)) (P : Finset (Fin M → ℝ≥0))
    (hP : ∀ p ∈ P, ∀ l, l ∉ S → p l = 0) :
    ∃ c : Fin M → ℕ, (∀ l, c l ≠ 0 ↔ l ∈ S) ∧
      ∀ p ∈ P, ∀ q ∈ P,
        (∑ l ∈ S, (c l : ℝ≥0) * p l = ∑ l ∈ S, (c l : ℝ≥0) * q l) → p = q := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨fun _ ↦ 0, by simp, fun p hp q hq _ ↦ funext fun l ↦ ?_⟩
    rw [hP p hp l (Finset.notMem_empty l), hP q hq l (Finset.notMem_empty l)]
  | insert l₀ S' hl₀ ih =>
    let drop (p : Fin M → ℝ≥0) : Fin M → ℝ≥0 := fun l ↦ if l = l₀ then 0 else p l
    obtain ⟨c', hc', hinj'⟩ := ih (P.image drop) fun p' hp' l hl ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'; dsimp only [drop]; split_ifs with h
      · rfl
      · exact hP p hp l (fun hm ↦ (Finset.mem_insert.mp hm).elim h hl)
    let badPair (pq : (Fin M → ℝ≥0) × (Fin M → ℝ≥0)) : Set ℕ :=
      {N : ℕ | pq.1 l₀ ≠ pq.2 l₀ ∧
        (N : ℝ≥0) * pq.1 l₀ + ∑ l ∈ S', (c' l : ℝ≥0) * pq.1 l =
          (N : ℝ≥0) * pq.2 l₀ + ∑ l ∈ S', (c' l : ℝ≥0) * pq.2 l}
    have hsub (pq : (Fin M → ℝ≥0) × (Fin M → ℝ≥0)) : (badPair pq).Subsingleton := by
      intro n₁ hn₁ n₂ hn₂
      have hne : ((pq.1 l₀ : ℝ) - (pq.2 l₀ : ℝ)) ≠ 0 :=
        sub_ne_zero.mpr (NNReal.coe_injective.ne hn₁.1)
      have e1 := congrArg NNReal.toReal hn₁.2; have e2 := congrArg NNReal.toReal hn₂.2
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast] at e1 e2
      have hmul : ((n₁ : ℝ) - (n₂ : ℝ)) * ((pq.1 l₀ : ℝ) - (pq.2 l₀ : ℝ)) = 0 := by linarith
      exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne))
    have hfin : (⋃ pq ∈ (P ×ˢ P : Finset _), badPair pq).Finite :=
      (P ×ˢ P).finite_toSet.biUnion fun pq _ ↦ (hsub pq).finite
    let N : ℕ := hfin.toFinset.sup id + 1
    have hNbad : N ∉ ⋃ pq ∈ (P ×ˢ P : Finset _), badPair pq := fun hmem ↦ by
      have hle : N ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
      omega
    refine ⟨Function.update c' l₀ N, fun l ↦ ?_, fun p hp q hq heq ↦ ?_⟩
    · by_cases h : l = l₀; · subst h; simp [N]
      · simp [h, hc' l]
    · simp only [Finset.sum_insert hl₀, Function.update_self] at heq
      have hsum_eq (r : Fin M → ℝ≥0) :
          ∑ l ∈ S', (Function.update c' l₀ N l : ℝ≥0) * r l = ∑ l ∈ S', (c' l : ℝ≥0) * r l :=
        Finset.sum_congr rfl fun l hl ↦ by
          rw [Function.update_of_ne (fun h : l = l₀ ↦ hl₀ (h ▸ hl))]
      rw [hsum_eq p, hsum_eq q] at heq
      have hl₀eq : p l₀ = q l₀ := by
        by_contra hne
        exact hNbad (Set.mem_biUnion (x := (p, q)) (Finset.mem_product.mpr ⟨hp, hq⟩) ⟨hne, heq⟩)
      rw [hl₀eq] at heq
      have hdrop (r : Fin M → ℝ≥0) :
          ∑ l ∈ S', (c' l : ℝ≥0) * drop r l = ∑ l ∈ S', (c' l : ℝ≥0) * r l :=
        Finset.sum_congr rfl fun l hl ↦ by
          dsimp only [drop]; split_ifs with h; · exact absurd (h ▸ hl) hl₀
          · rfl
      have hdp := hinj' (drop p) (Finset.mem_image_of_mem drop hp)
        (drop q) (Finset.mem_image_of_mem drop hq) (by rw [hdrop, hdrop]; exact add_left_cancel heq)
      funext l; by_cases h : l = l₀; · subst h; exact hl₀eq
      · simpa [drop, h] using congrFun hdp l

private noncomputable def tropFinDom {M : ℕ} (v : Fin M → ℝ≥0∞) : Finset (Fin M) :=
  by classical exact Finset.univ.filter fun j ↦ v j ≠ ⊤

private lemma mem_tropFinDom_iff {M : ℕ} {v : Fin M → ℝ≥0∞} {j : Fin M} :
    j ∈ tropFinDom v ↔ v j ≠ ⊤ := by
  classical simp [tropFinDom]

private lemma trop_iInf_lt_top_iff {ι : Type*} {M : ℕ} (T : Finset (Fin M))
    (F : ι → Fin M → ℝ≥0∞) :
    (⨅ i : ι, ∑ j : Fin M, ((if j ∈ T then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) * F i j) < ⊤ ↔
      ∃ i : ι, T ⊆ tropFinDom (F i) := by
  rw [iInf_lt_iff]; refine exists_congr fun i ↦ ?_
  rw [ENNReal.sum_lt_top]; constructor
  · intro h j hj; refine mem_tropFinDom_iff.mpr fun ht ↦ ?_
    have := h j (Finset.mem_univ j); simp [hj, ht] at this
  · intro h j _; split_ifs with hj
    · simpa using (mem_tropFinDom_iff.mp (h hj)).lt_top
    · simp

private lemma trop_sum_eq_ite {M : ℕ} (S₀ : Finset (Fin M)) (c : Fin M → ℕ)
    (hc : ∀ j, c j ≠ 0 ↔ j ∈ S₀) (v : Fin M → ℝ≥0∞) (hmax : S₀ ⊆ tropFinDom v → tropFinDom v = S₀) :
    (∑ j : Fin M, (c j : ℝ≥0∞) * v j) =
      if tropFinDom v = S₀ then ((∑ j ∈ S₀, (c j : ℝ≥0) * (v j).toNNReal : ℝ≥0) : ℝ≥0∞) else ⊤ := by
  have hsp : ∑ j : Fin M, (c j : ℝ≥0∞) * v j = ∑ j ∈ S₀, (c j : ℝ≥0∞) * v j := by
    rw [← Finset.sum_subset (Finset.subset_univ S₀)]
    intro j _ hj; simp [not_not.mp ((hc j).not.mpr hj)]
  rw [hsp]; split_ifs with hdom
  · rw [ennreal_coe_finset_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [ENNReal.coe_toNNReal (mem_tropFinDom_iff.mp (hdom.symm ▸ hj))]
  · have hnsub : ¬ S₀ ⊆ tropFinDom v := fun hs ↦ hdom (hmax hs)
    obtain ⟨j, hj, hnj⟩ := Finset.not_subset.mp hnsub
    have htop : v j = ⊤ := by by_contra hne; exact hnj (mem_tropFinDom_iff.mpr hne)
    have hterm : (c j : ℝ≥0∞) * v j = ⊤ := by
      rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr ((hc j).mpr hj))]
    exact eq_top_iff.mpr (hterm ▸ Finset.single_le_sum
      (f := fun l ↦ (c l : ℝ≥0∞) * v l) (fun _ _ ↦ zero_le) hj)

/-- **Finite rigidity of `TropSemiring`**: elementarily equivalent finite
`TropSemiring`-interpretations over a finite relational vocabulary are isomorphic. -/
theorem elemEquivFin_implies_isomorphic_trop {L : Language.{u, v}} [Finite (Σ k, L.Relations k)]
    {A : Type w} {B : Type w'} [Fintype A] [Fintype B]
    {πA : Interp L A TropSemiring} {πB : Interp L B TropSemiring}
    (heq : Interp.ElemEquivFin πA Fin.elim0 πB Fin.elim0) : Interp.Isomorphic πA πB := by
  classical
  have hcard : Fintype.card A = Fintype.card B := le_antisymm
    ((evalFin_distinctSentence_trop_cost πB (Fintype.card A)).mp <| by
      rw [← (Interp.elemEquivFin_def _ _ _ _).mp heq (nnfEx _ (allNeFormula _))]
      exact (evalFin_distinctSentence_trop_cost πA (Fintype.card A)).mpr le_rfl)
    ((evalFin_distinctSentence_trop_cost πA (Fintype.card B)).mp <| by
      rw [(Interp.elemEquivFin_def _ _ _ _).mp heq (nnfEx _ (allNeFormula _))]
      exact (evalFin_distinctSentence_trop_cost πB (Fintype.card B)).mpr le_rfl)
  set k := Fintype.card A
  let _ := Fintype.ofFinite (InstLiteral L (Fin k))
  set M := Fintype.card (InstLiteral L (Fin k))
  let litEnum : Fin M ≃ InstLiteral L (Fin k) := (Fintype.equivFin _).symm
  let VA : (Fin k ≃ A) → Fin M → ℝ≥0∞ := fun σ j ↦ (πA ((litEnum j).map σ)).cost
  let WB : (Fin k ≃ B) → Fin M → ℝ≥0∞ := fun τ j ↦ (πB ((litEnum j).map τ)).cost
  have hmin (c : Fin M → ℕ) :
      (⨅ σ : Fin k ≃ A, ∑ j : Fin M, (c j : ℝ≥0∞) * VA σ j) =
      (⨅ τ : Fin k ≃ B, ∑ j : Fin M, (c j : ℝ≥0∞) * WB τ j) := by
    have h1 := congrArg TropSemiring.cost
      ((Interp.elemEquivFin_def _ _ _ _).mp heq (minLinSentence k M litEnum c))
    rwa [evalFin_minLinSentence_trop_cost πA rfl M litEnum c,
      evalFin_minLinSentence_trop_cost πB hcard.symm M litEnum c] at h1
  have hdom_iff (T : Finset (Fin M)) :
      (∃ σ : Fin k ≃ A, T ⊆ tropFinDom (VA σ)) ↔ (∃ τ : Fin k ≃ B, T ⊆ tropFinDom (WB τ)) := by
    rw [← trop_iInf_lt_top_iff T VA, hmin (fun j ↦ if j ∈ T then 1 else 0),
      trop_iInf_lt_top_iff T WB]
  let F : Finset (Finset (Fin M)) := Finset.univ.image fun σ : Fin k ≃ A ↦ tropFinDom (VA σ)
  have hFne : F.Nonempty := ⟨tropFinDom (VA (Fintype.equivFin A).symm),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨S₀, hS₀F, hS₀max⟩ := Finset.exists_max_image F Finset.card hFne
  have hmaxA (σ : Fin k ≃ A) (hsub : S₀ ⊆ tropFinDom (VA σ)) : tropFinDom (VA σ) = S₀ :=
    (Finset.eq_of_subset_of_card_le hsub
      (hS₀max _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))).symm
  have hmaxB (τ : Fin k ≃ B) (hsub : S₀ ⊆ tropFinDom (WB τ)) : tropFinDom (WB τ) = S₀ := by
    obtain ⟨σ, hσ⟩ := (hdom_iff (tropFinDom (WB τ))).mpr ⟨τ, Finset.Subset.rfl⟩
    have hle := (Finset.card_le_card hσ).trans
      (hS₀max _ (Finset.mem_image_of_mem _ (Finset.mem_univ σ)))
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm
  let A₀ := Finset.univ.filter fun σ : Fin k ≃ A ↦ tropFinDom (VA σ) = S₀
  let B₀ := Finset.univ.filter fun τ : Fin k ≃ B ↦ tropFinDom (WB τ) = S₀
  have hA₀ne : A₀.Nonempty := by
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hS₀F
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
  have hB₀ne : B₀.Nonempty := by
    obtain ⟨σ, hσ⟩ := hA₀ne
    obtain ⟨τ, hτ⟩ := (hdom_iff S₀).mp ⟨σ, (Finset.mem_filter.mp hσ).2 ▸ Finset.Subset.rfl⟩
    exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmaxB τ hτ⟩⟩
  let res (u : Fin M → ℝ≥0∞) : Fin M → ℝ≥0 := fun j ↦ if j ∈ S₀ then (u j).toNNReal else 0
  let P : Finset (Fin M → ℝ≥0) := A₀.image (res ∘ VA) ∪ B₀.image (res ∘ WB)
  obtain ⟨c, hc, hinj⟩ := exists_nat_weights_inj S₀ P fun p hp j hj ↦ by
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; simp [res, hj]
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2; simp [res, hj]
  obtain ⟨σ₀, hσ₀A, hσ₀min⟩ :=
    Finset.exists_min_image A₀ (fun σ ↦ ∑ j ∈ S₀, (c j : ℝ≥0) * res (VA σ) j) hA₀ne
  obtain ⟨τ₀, hτ₀B, hτ₀min⟩ :=
    Finset.exists_min_image B₀ (fun τ ↦ ∑ j ∈ S₀, (c j : ℝ≥0) * res (WB τ) j) hB₀ne
  have hdomA : tropFinDom (VA σ₀) = S₀ := (Finset.mem_filter.mp hσ₀A).2
  have hdomB : tropFinDom (WB τ₀) = S₀ := (Finset.mem_filter.mp hτ₀B).2
  have hres_sum (u : Fin M → ℝ≥0∞) :
      ∑ j ∈ S₀, (c j : ℝ≥0) * res u j = ∑ j ∈ S₀, (c j : ℝ≥0) * (u j).toNNReal :=
    Finset.sum_congr rfl fun j hj ↦ by simp [res, hj]
  have hinfA : (⨅ σ : Fin k ≃ A, ∑ j : Fin M, (c j : ℝ≥0∞) * VA σ j) =
      ((∑ j ∈ S₀, (c j : ℝ≥0) * res (VA σ₀) j : ℝ≥0) : ℝ≥0∞) := by
    apply le_antisymm
    · exact (iInf_le _ σ₀).trans_eq (by
        rw [trop_sum_eq_ite S₀ c hc (VA σ₀) (hmaxA σ₀), hdomA, hres_sum]; simp only [↓reduceIte])
    · refine le_iInf fun σ ↦ ?_; rw [trop_sum_eq_ite S₀ c hc (VA σ) (hmaxA σ)]; split_ifs with hσ
      · rw [← hres_sum (VA σ)]
        exact ENNReal.coe_le_coe.mpr (hσ₀min σ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩))
      · exact le_top
  have hinfB : (⨅ τ : Fin k ≃ B, ∑ j : Fin M, (c j : ℝ≥0∞) * WB τ j) =
      ((∑ j ∈ S₀, (c j : ℝ≥0) * res (WB τ₀) j : ℝ≥0) : ℝ≥0∞) := by
    apply le_antisymm
    · exact (iInf_le _ τ₀).trans_eq (by
        rw [trop_sum_eq_ite S₀ c hc (WB τ₀) (hmaxB τ₀), hdomB, hres_sum]; simp only [↓reduceIte])
    · refine le_iInf fun τ ↦ ?_; rw [trop_sum_eq_ite S₀ c hc (WB τ) (hmaxB τ)]; split_ifs with hτ
      · rw [← hres_sum (WB τ)]
        exact ENNReal.coe_le_coe.mpr (hτ₀min τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩))
      · exact le_top
  have hresEq : res (VA σ₀) = res (WB τ₀) := hinj _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hσ₀A))
    _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hτ₀B))
    (ENNReal.coe_inj.mp (hinfA.symm.trans ((hmin c).trans hinfB)))
  refine Interp.isomorphic_iff.mpr ⟨⟨σ₀.symm.trans τ₀, fun l ↦ TropSemiring.ext ?_⟩⟩
  let j : Fin M := litEnum.symm (l.map σ₀.symm)
  have hVAj : VA σ₀ j = (πA l).cost := by
    simp only [VA, j, Equiv.apply_symm_apply, InstLiteral.map_comp]
    rw [show (σ₀ ∘ σ₀.symm : A → A) = id from funext σ₀.apply_symm_apply, InstLiteral.map_id]
  have hWBj : WB τ₀ j = (πB (l.map (σ₀.symm.trans τ₀))).cost := by
    simp only [WB, j, Equiv.apply_symm_apply, InstLiteral.map_comp, Equiv.coe_trans]
  rw [← hVAj, ← hWBj]; by_cases hj : j ∈ S₀
  · have hA : VA σ₀ j ≠ ⊤ := mem_tropFinDom_iff.mp (hdomA.symm ▸ hj)
    have hB : WB τ₀ j ≠ ⊤ := mem_tropFinDom_iff.mp (hdomB.symm ▸ hj)
    have hr := congrFun hresEq j; simp only [res, hj, ↓reduceIte] at hr
    rw [← ENNReal.coe_toNNReal hA, ← ENNReal.coe_toNNReal hB, hr]
  · have hA : VA σ₀ j = ⊤ := by by_contra hne; exact hj (hdomA ▸ mem_tropFinDom_iff.mpr hne)
    have hB : WB τ₀ j = ⊤ := by by_contra hne; exact hj (hdomB ▸ mem_tropFinDom_iff.mpr hne)
    rw [hA, hB]

/-- Finite rigidity of `ViterbiSemiring`, via `viterbiTropRingEquiv : 𝕍 ≃+* 𝕋`. -/
theorem elemEquivFin_implies_isomorphic_viterbi {L : Language.{u, v}} [Finite (Σ k, L.Relations k)]
    {A : Type w} {B : Type w'} [Fintype A] [Fintype B]
    {πA : Interp L A ViterbiSemiring} {πB : Interp L B ViterbiSemiring}
    (heq : Interp.ElemEquivFin πA Fin.elim0 πB Fin.elim0) : Interp.Isomorphic πA πB := by
  have ht : Interp.ElemEquivFin (πA.mapVal viterbiTropRingEquiv.toRingHom) Fin.elim0
      (πB.mapVal viterbiTropRingEquiv.toRingHom) Fin.elim0 := by
    rw [Interp.elemEquivFin_def]; intro φ
    rw [← Interp.evalFin_comp viterbiTropRingEquiv.toRingHom,
      ← Interp.evalFin_comp viterbiTropRingEquiv.toRingHom,
      (Interp.elemEquivFin_def _ _ _ _).mp heq φ]
  obtain ⟨σ⟩ := Interp.isomorphic_iff.mp (elemEquivFin_implies_isomorphic_trop ht)
  refine Interp.isomorphic_iff.mpr ⟨⟨σ.equiv, fun l ↦ viterbiTropRingEquiv.injective ?_⟩⟩
  simpa only [Interp.mapVal_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using σ.map_lit' l

/-- Finite completeness of `G` on `TropSemiring`. -/
theorem gCompleteFin_tropSemiring : GCompleteFin TropSemiring :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ heq ↦ (elemEquivFin_implies_isomorphic_trop heq).efUnrestrictedWin

/-- Finite completeness of `G` on `ViterbiSemiring`. -/
theorem gCompleteFin_viterbiSemiring : GCompleteFin ViterbiSemiring :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ heq ↦
    (elemEquivFin_implies_isomorphic_viterbi heq).efUnrestrictedWin

/-- Finite completeness of `G` on `ℕ`. -/
theorem gCompleteFin_nat : GCompleteFin ℕ :=
  fun _ _ _ _ _ _ _ _ _ πA πB hA hB heq ↦ efUnrestrictedWin_iff.mpr fun m ↦
    gmCompleteFin_nat m πA πB hA hB ((Interp.rankEquivFin_def _ _ _ _ _).mpr fun φ _ ↦
      (Interp.elemEquivFin_def _ _ _ _).mp heq φ)

/-- Finite completeness of `G` on `ℕ[X]`. -/
theorem gCompleteFin_natPolySemiring {X : Type u} : GCompleteFin (NatPolySemiring X) :=
  fun _ _ _ _ _ _ _ _ _ πA πB hA hB heq ↦ efUnrestrictedWin_iff.mpr fun m ↦
    gmCompleteFin_natPolySemiring m πA πB hA hB ((Interp.rankEquivFin_def _ _ _ _ _).mpr fun φ _ ↦
      (Interp.elemEquivFin_def _ _ _ _).mp heq φ)

/-- Finite completeness of `G` on `𝕋`, `𝕍`, `ℕ`, and `ℕ[X]`: if Spoiler wins `G(π_A, π_B)` on
finite model-defining `S`-interpretations, then `π_A ≢ π_B`. -/
theorem prop_compl_finite_trop_vit_nat_natX {X : Type u} :
    GCompleteFin TropSemiring ∧ GCompleteFin ViterbiSemiring ∧
      GCompleteFin ℕ ∧ GCompleteFin (NatPolySemiring X) :=
  ⟨gCompleteFin_tropSemiring, gCompleteFin_viterbiSemiring, gCompleteFin_nat,
    gCompleteFin_natPolySemiring⟩

end TropFiniteRigidity

/-! ### Part 2: Infinitary Incompleteness on `𝕋` and `𝕍` -/

section TropViterbiIncompleteness

/-- First `TropSemiring`-interpretation in Theorem `thm-complVG`: `R(2l) = 0`, `R(2l+1) = 1`. -/
noncomputable def complVGInterpA : Interp monadicLang ℕ TropSemiring where
  val l := match l.arity, l.rel, l.args with
    | 1, (), args => if l.pos then (if Even (args 0) then ⟨0⟩ else ⟨1⟩) else 0

/-- Second `TropSemiring`-interpretation in Theorem `thm-complVG`: `R(2l) = 0`, `R(2l+1) = 2`. -/
noncomputable def complVGInterpB : Interp monadicLang ℕ TropSemiring where
  val l := match l.arity, l.rel, l.args with
    | 1, (), args => if l.pos then (if Even (args 0) then ⟨0⟩ else ⟨2⟩) else 0

@[simp] theorem complVGInterpA_apply_true (args : Fin 1 → ℕ) :
    complVGInterpA ⟨1, (), true, args⟩ = if Even (args 0) then ⟨0⟩ else ⟨1⟩ := by rfl
@[simp] theorem complVGInterpA_apply_false (args : Fin 1 → ℕ) :
    complVGInterpA ⟨1, (), false, args⟩ = 0 := by rfl
@[simp] theorem complVGInterpB_apply_true (args : Fin 1 → ℕ) :
    complVGInterpB ⟨1, (), true, args⟩ = if Even (args 0) then ⟨0⟩ else ⟨2⟩ := by rfl
@[simp] theorem complVGInterpB_apply_false (args : Fin 1 → ℕ) :
    complVGInterpB ⟨1, (), false, args⟩ = 0 := by rfl

private lemma isModelDefining_monadic_trop {π : Interp monadicLang ℕ TropSemiring}
    (ht : ∀ a, π ⟨1, (), true, a⟩ ≠ 0) (hf : ∀ a, π ⟨1, (), false, a⟩ = 0) :
    π.IsModelDefining :=
  Interp.isModelDefining_iff.mpr fun ⟨k, r, p, a⟩ ↦ match k, r with
    | 1, () => by rw [lit_neg_mk]; cases p <;> simp [ht a, hf a]

theorem complVGInterpA_isModelDefining : complVGInterpA.IsModelDefining :=
  isModelDefining_monadic_trop (fun a h ↦ by
    rw [complVGInterpA_apply_true] at h
    have hc := congrArg TropSemiring.cost h; split_ifs at hc <;> simp at hc) (fun _ ↦ rfl)

theorem complVGInterpB_isModelDefining : complVGInterpB.IsModelDefining :=
  isModelDefining_monadic_trop (fun a h ↦ by
    rw [complVGInterpB_apply_true] at h
    have hc := congrArg TropSemiring.cost h; split_ifs at hc <;> simp at hc) (fun _ ↦ rfl)

theorem not_efWin_one_complVG :
    ¬ EFWin 1 complVGInterpA Fin.elim0 complVGInterpB Fin.elim0 := fun hw ↦ by
  obtain ⟨y, hy⟩ := ((efWin_succ 0 _ _ _ _).mp hw).2.1 1
  have hl := (Interp.localIso_iff.mp ((efWin_zero _ _ _ _).mp hy)).2 ⟨1, (), true, fun _ ↦ 0⟩
  rw [lit_map_mk, lit_map_mk] at hl
  have h1 : (Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 1 ∘ fun _ : Fin 1 ↦ (0 : Fin 1)) 0 = 1 := rfl
  have h2 : (Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 y ∘ fun _ : Fin 1 ↦ (0 : Fin 1)) 0 = y := rfl
  simp only [complVGInterpA_apply_true, complVGInterpB_apply_true, h1, h2] at hl
  have hc := congrArg TropSemiring.cost hl
  have hno1 : ¬ Even (1 : ℕ) := by decide
  simp only [hno1, ↓reduceIte] at hc
  split_ifs at hc; · exact one_ne_zero hc
  · exact (by norm_num : (1 : ℝ≥0∞) ≠ 2) hc

private lemma eval_mono_of_le {L : Language.{u, v}} {A : Type w} {S : Type s} [InfinitarySemiring S]
    {π₁ π₂ : Interp L A S} (hπ : ∀ l, π₁ l ≤ π₂ l) :
    ∀ {n : ℕ} (φ : NNFFormula L n) (a : Fin n → A), π₁.eval φ a ≤ π₂.eval φ a
  | _, .verum, _ => by rw [Interp.eval_verum, Interp.eval_verum]
  | _, .falsum, _ => by rw [Interp.eval_falsum, Interp.eval_falsum]
  | _, .eq _ _, _ => by rw [Interp.eval_eq, Interp.eval_eq]
  | _, .ne _ _, _ => by rw [Interp.eval_ne, Interp.eval_ne]
  | _, .lit l, a => by rw [Interp.eval_lit, Interp.eval_lit]; exact hπ (l.map a)
  | _, .disj φ ψ, a => by
      rw [Interp.eval_disj, Interp.eval_disj]
      exact add_le_add (eval_mono_of_le hπ φ a) (eval_mono_of_le hπ ψ a)
  | _, .conj φ ψ, a => by
      rw [Interp.eval_conj, Interp.eval_conj]
      exact mul_le_mul' (eval_mono_of_le hπ φ a) (eval_mono_of_le hπ ψ a)
  | _, .ex φ, a => by
      rw [Interp.eval_ex, Interp.eval_ex]
      exact isum_mono fun x ↦ eval_mono_of_le hπ φ (Fin.snoc a x)
  | _, .all φ, a => by
      rw [Interp.eval_all, Interp.eval_all]
      exact iprod_mono fun x ↦ eval_mono_of_le hπ φ (Fin.snoc a x)

private lemma complVG_eval_even_zero_or_top :
    ∀ {n : ℕ} (φ : NNFFormula monadicLang n) (a : Fin n → ℕ), (∀ i, Even (a i)) →
      (complVGInterpA.eval φ a).cost = 0 ∨ (complVGInterpA.eval φ a).cost = ⊤
  | _, .verum, _, _ => Or.inl (by simp)
  | _, .falsum, _, _ => Or.inr (by simp)
  | _, .eq i j, a, _ => by rw [Interp.eval_eq]; split_ifs <;> simp
  | _, .ne i j, a, _ => by rw [Interp.eval_ne]; split_ifs <;> simp
  | _, .lit ⟨k, r, p, args⟩, a, ha => match k, r with
    | 1, () => by rw [Interp.eval_lit, lit_map_mk]; cases p <;> simp [ha (args 0)]
  | _, .disj φ ψ, a, ha => by
    rw [Interp.eval_disj, TropSemiring.add_cost]
    rcases complVG_eval_even_zero_or_top φ a ha with h1 | h1 <;>
      rcases complVG_eval_even_zero_or_top ψ a ha with h2 | h2 <;> simp [h1, h2]
  | _, .conj φ ψ, a, ha => by
    rw [Interp.eval_conj, TropSemiring.mul_cost]
    rcases complVG_eval_even_zero_or_top φ a ha with h1 | h1 <;>
      rcases complVG_eval_even_zero_or_top ψ a ha with h2 | h2 <;> simp [h1, h2]
  | _, .ex φ, a, ha => by
    rw [Interp.eval_ex, isum_tropSemiring_cost]
    by_cases hex : ∃ x : ℕ, Even x ∧ (complVGInterpA.eval φ (Fin.snoc a x)).cost = 0
    · obtain ⟨x, _, hx⟩ := hex; exact Or.inl (le_antisymm ((iInf_le _ x).trans_eq hx) zero_le)
    · push Not at hex; right; refine top_unique (le_iInf fun x ↦ ?_)
      by_cases hxe : Even x
      · have ih := complVG_eval_even_zero_or_top φ (Fin.snoc a x) fun i ↦ by
          cases i using Fin.lastCases <;> simp [ha, hxe]
        exact le_of_eq (ih.resolve_left (hex x hxe)).symm
      · let c : ℕ := 2 * (Finset.univ.sup a + 1)
        have hce : Even c := ⟨Finset.univ.sup a + 1, by omega⟩
        have hca (i : Fin _) : a i < c := by
          have := Finset.le_sup (f := a) (Finset.mem_univ i); omega
        have hctop : (complVGInterpA.eval φ (Fin.snoc a c)).cost = ⊤ :=
          (complVG_eval_even_zero_or_top φ (Fin.snoc a c) fun i ↦ by
            cases i using Fin.lastCases <;> simp [ha, hce]).resolve_left (hex c hce)
        let π' : Interp monadicLang ℕ TropSemiring := ⟨fun l ↦ match l.arity, l.rel, l.args with
          | 1, (), args => if l.pos then (if args 0 = c then ⟨1⟩
              else if Even (args 0) then ⟨0⟩ else ⟨1⟩) else 0⟩
        have hle : ∀ l, π' l ≤ complVGInterpA l := fun ⟨k, r, p, args⟩ ↦ match k, r with
          | 1, () => by
            cases p; · exact le_rfl
            · change (if args 0 = c then (⟨1⟩ : TropSemiring)
                else if Even (args 0) then ⟨0⟩ else ⟨1⟩) ≤ _
              rw [complVGInterpA_apply_true, TropSemiring.le_iff_cost_ge]; split_ifs <;> simp
        have hmon : (complVGInterpA.eval φ (Fin.snoc a c)).cost ≤ (π'.eval φ (Fin.snoc a c)).cost :=
          TropSemiring.le_iff_cost_ge.mp (eval_mono_of_le hle φ (Fin.snoc a c))
        let f (y : ℕ) : ℕ :=
          if y % 2 = 0 then (if y < c then y else if y = c then x else y - 2)
          else (if y < x then y else y + 2)
        let g (z : ℕ) : ℕ :=
          if z % 2 = 0 then (if z < c then z else z + 2)
          else (if z < x then z else if z = x then c else z - 2)
        have hxm : x % 2 = 1 := by rw [Nat.even_iff] at hxe; omega
        have hcm : c % 2 = 0 := by omega
        let eqv : ℕ ≃ ℕ :=
          { toFun := f, invFun := g
            left_inv := fun y ↦ by dsimp only [f, g]; split_ifs <;> omega
            right_inv := fun z ↦ by dsimp only [f, g]; split_ifs <;> omega }
        let hiso : Interp.Iso π' complVGInterpA := ⟨eqv, fun ⟨k, r, p, args⟩ ↦ match k, r with
          | 1, () => by
            rw [lit_map_mk]; cases p; · rfl
            · change (if args 0 = c then (⟨1⟩ : TropSemiring)
                else if Even (args 0) then ⟨0⟩ else ⟨1⟩) = _
              rw [complVGInterpA_apply_true]; simp only [Function.comp_apply, Nat.even_iff]
              change _ = if f (args 0) % 2 = 0 then _ else _; dsimp only [f]
              split_ifs <;> first | rfl | omega⟩
        have hsnoc : eqv ∘ Fin.snoc a c = Fin.snoc a x := funext fun i ↦ by
          cases i using Fin.lastCases with
          | last =>
            simp only [Function.comp_apply, Fin.snoc_last]; change f c = x
            dsimp only [f]; split_ifs <;> omega
          | cast j =>
            simp only [Function.comp_apply, Fin.snoc_castSucc]; change f (a j) = a j
            have hjm : a j % 2 = 0 := Nat.even_iff.mp (ha j)
            have hjl := hca j; dsimp only [f]; split_ifs; omega
        have heq_val := hiso.eval_eq φ (Fin.snoc a c); dsimp only [hiso] at heq_val
        rw [hsnoc] at heq_val
        exact (hctop ▸ hmon).trans_eq (congrArg TropSemiring.cost heq_val)
  | _, .all φ, a, ha => by
    rw [Interp.eval_all, iprod_tropSemiring_cost]
    by_cases hex : ∃ x : ℕ, Even x ∧ (complVGInterpA.eval φ (Fin.snoc a x)).cost = ⊤
    · obtain ⟨x, _, hx⟩ := hex; right
      exact top_unique (le_trans (by simp [hx]) (le_iSup
        (fun s : Finset ℕ ↦ ∑ y ∈ s, (complVGInterpA.eval φ (Fin.snoc a y)).cost) {x}))
    · push Not at hex
      have hev (x : ℕ) (hxe : Even x) : (complVGInterpA.eval φ (Fin.snoc a x)).cost = 0 :=
        (complVG_eval_even_zero_or_top φ (Fin.snoc a x) fun i ↦ by
          cases i using Fin.lastCases <;> simp [ha, hxe]).resolve_right (hex x hxe)
      set s₀ := (complVGInterpA.eval φ (Fin.snoc a 1)).cost
      have hodd (x : ℕ) (hxo : ¬ Even x) : (complVGInterpA.eval φ (Fin.snoc a x)).cost = s₀ := by
        let eqv := Equiv.swap (1 : ℕ) x
        have hev_eqv (y : ℕ) : Even (eqv y) ↔ Even y := by
          by_cases h1 : y = 1
          · subst h1; simp [eqv, hxo, show ¬ Even (1 : ℕ) by decide]
          · by_cases hx : y = x
            · subst hx; simp [eqv, hxo, show ¬ Even (1 : ℕ) by decide]
            · simp [eqv, Equiv.swap_apply_of_ne_of_ne h1 hx]
        let hiso : Interp.Iso complVGInterpA complVGInterpA :=
          ⟨eqv, fun ⟨k, r, p, args⟩ ↦ match k, r with
            | 1, () => by
              rw [lit_map_mk]; cases p; · rfl
              · simp [complVGInterpA_apply_true, hev_eqv]⟩
        have hsnoc : eqv ∘ Fin.snoc a 1 = Fin.snoc a x := funext fun i ↦ by
          cases i using Fin.lastCases with
          | last => simp [eqv]
          | cast j =>
            have h1 : a j ≠ 1 := fun h ↦ (by decide : ¬ Even (1 : ℕ)) (h ▸ ha j)
            have hx : a j ≠ x := fun h ↦ hxo (h ▸ ha j)
            simp [eqv, Equiv.swap_apply_of_ne_of_ne h1 hx]
        have heq_val := hiso.eval_eq φ (Fin.snoc a 1); dsimp only [hiso] at heq_val
        rw [hsnoc] at heq_val; exact (congrArg TropSemiring.cost heq_val).symm
      by_cases hs0 : s₀ = 0
      · left; refine le_antisymm
          (iSup_le fun s ↦ le_of_eq (Finset.sum_eq_zero fun x _ ↦ ?_)) zero_le
        by_cases hxe : Even x; · exact hev x hxe
        · rw [hodd x hxe, hs0]
      · right; refine top_unique ?_
        have hsup : (⨆ N : ℕ, (N : ℝ≥0∞) * s₀) = ⊤ := by
          rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul hs0]
        rw [← hsup]; refine iSup_le fun N ↦ ?_
        let S : Finset ℕ := (Finset.range N).image (fun k ↦ 2 * k + 1)
        have hcardS : S.card = N := by
          rw [Finset.card_image_of_injective _ fun _ _ h ↦ by omega, Finset.card_range]
        have hsumS : ∑ y ∈ S, (complVGInterpA.eval φ (Fin.snoc a y)).cost = (N : ℝ≥0∞) * s₀ := by
          rw [Finset.sum_congr rfl fun y hy ↦ ?_, Finset.sum_const, hcardS, nsmul_eq_mul]
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
          exact hodd (2 * k + 1) (by rw [Nat.even_iff]; omega)
        exact hsumS ▸ le_iSup
          (fun s : Finset ℕ ↦ ∑ y ∈ s, (complVGInterpA.eval φ (Fin.snoc a y)).cost) S

/-- Infinitary endomorphism `cost ↦ 2 * cost` on `TropSemiring`. -/
noncomputable def dblTropInfHom : InfinitaryHom TropSemiring TropSemiring where
  toRingHom :=
    { toFun := fun x ↦ ⟨2 * x.cost⟩
      map_one' := by ext; simp
      map_mul' := fun x y ↦ by ext; simp [mul_add]
      map_zero' := by ext; simp [ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
      map_add' := fun x y ↦ by
        ext; simp only [TropSemiring.add_cost]
        rcases le_total x.cost y.cost with h | h
        · rw [min_eq_left h, min_eq_left (mul_le_mul' le_rfl h)]
        · rw [min_eq_right h, min_eq_right (mul_le_mul' le_rfl h)] }
  map_isum_carrier' μ := by
    ext; simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, isum_tropSemiring_cost]
    apply le_antisymm (le_iInf fun i ↦ mul_le_mul' le_rfl (iInf_le _ i))
    have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hle : (2 : ℝ≥0∞)⁻¹ * (⨅ i : MultCarrier μ, 2 * i.1.cost) ≤ ⨅ i : MultCarrier μ, i.1.cost :=
      le_iInf fun i ↦ (mul_le_mul' (le_refl (2 : ℝ≥0∞)⁻¹) (iInf_le _ i)).trans_eq (by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h20 h2t, one_mul])
    simpa [← mul_assoc, ENNReal.mul_inv_cancel h20 h2t] using mul_le_mul' (le_refl (2 : ℝ≥0∞)) hle
  map_iprod_carrier' _ := by
    ext; simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, iprod_tropSemiring_cost,
      ENNReal.mul_iSup]
    exact iSup_congr fun s ↦ Finset.mul_sum s _ 2

@[simp] theorem dblTropInfHom_cost (x : TropSemiring) : (dblTropInfHom x).cost = 2 * x.cost := by
  rw [← InfinitaryHom.coe_toRingHom]; rfl

/-- Elementary equivalence `complVGInterpA ≡ complVGInterpB`. -/
theorem complVG_elemEquiv :
    Interp.ElemEquiv complVGInterpA Fin.elim0 complVGInterpB Fin.elim0 := by
  have hmap : complVGInterpA.mapVal dblTropInfHom = complVGInterpB :=
    DFunLike.ext _ _ fun ⟨k, r, p, a⟩ ↦ match k, r with
      | 1, () => by
        cases p
        · rw [Interp.mapVal_apply, complVGInterpA_apply_false, complVGInterpB_apply_false,
            InfinitaryHom.map_zero]
        · rw [Interp.mapVal_apply, complVGInterpA_apply_true, complVGInterpB_apply_true]
          split_ifs <;> ext <;> simp
  rw [Interp.elemEquiv_def]; intro φ; rw [← hmap, ← Interp.eval_comp dblTropInfHom]
  rcases complVG_eval_even_zero_or_top φ Fin.elim0 (fun i ↦ i.elim0) with h0 | htop
  · ext; rw [dblTropInfHom_cost, h0, mul_zero]
  · ext; rw [dblTropInfHom_cost, htop, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]

/-- Infinitary incompleteness on `TropSemiring`: there are model-defining
`TropSemiring`-interpretations `π_A, π_B` with `π_A ≡ π_B` on which Spoiler wins `G_1`. -/
theorem thm_complVG :
    ∃ (πA πB : Interp monadicLang ℕ TropSemiring),
      πA.IsModelDefining ∧ πB.IsModelDefining ∧
      Interp.ElemEquiv πA Fin.elim0 πB Fin.elim0 ∧ ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0 :=
  ⟨complVGInterpA, complVGInterpB, complVGInterpA_isModelDefining, complVGInterpB_isModelDefining,
    complVG_elemEquiv, not_efWin_one_complVG⟩

private noncomputable def tropToViterbiInfHom : InfinitaryHom TropSemiring ViterbiSemiring where
  toRingHom := viterbiTropEquiv.toRingEquiv.symm.toRingHom
  map_isum_carrier' μ := viterbiTropEquiv.toRingEquiv.injective <| by
    have h := viterbiTropEquiv.map_isum'
      (fun x : MultCarrier μ ↦ viterbiTropEquiv.toRingEquiv.symm x.1)
    have hfg : (viterbiTropEquiv.toRingEquiv ∘
        fun x : MultCarrier μ ↦ viterbiTropEquiv.toRingEquiv.symm x.1) = Sigma.fst :=
      funext fun x ↦ viterbiTropEquiv.toRingEquiv.apply_symm_apply x.1
    rw [hfg] at h
    exact (viterbiTropEquiv.toRingEquiv.apply_symm_apply _).trans h.symm
  map_iprod_carrier' μ := viterbiTropEquiv.toRingEquiv.injective <| by
    have h := viterbiTropEquiv.map_iprod'
      (fun x : MultCarrier μ ↦ viterbiTropEquiv.toRingEquiv.symm x.1)
    have hfg : (viterbiTropEquiv.toRingEquiv ∘
        fun x : MultCarrier μ ↦ viterbiTropEquiv.toRingEquiv.symm x.1) = Sigma.fst :=
      funext fun x ↦ viterbiTropEquiv.toRingEquiv.apply_symm_apply x.1
    rw [hfg] at h
    exact (viterbiTropEquiv.toRingEquiv.apply_symm_apply _).trans h.symm

private lemma tropToViterbiInfHom_injective : Function.Injective tropToViterbiInfHom :=
  fun _ _ h ↦ by
    rw [← InfinitaryHom.coe_toRingHom, ← InfinitaryHom.coe_toRingHom] at h
    exact viterbiTropEquiv.toRingEquiv.symm.injective h

private lemma not_infCompletes_of_trop_hom {S : Type s} [InfinitarySemiring S]
    (h : InfinitaryHom TropSemiring S) (hinj : Function.Injective h) :
    ¬ GComplete S ∧ (∀ {m : ℕ}, 1 ≤ m → ¬ GmComplete S m) ∧
      (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmComplete S n m) ∧
      (∀ {m : ℕ}, 1 ≤ m → ¬ BGmComplete S m) :=
  not_infCompletes_of_injective_hom h hinj complVGInterpA_isModelDefining
    complVGInterpB_isModelDefining complVG_elemEquiv not_efWin_one_complVG

theorem not_gComplete_tropSemiring : ¬ GComplete TropSemiring :=
  (not_infCompletes_of_trop_hom (idInfHom TropSemiring) (idInfHom_injective _)).1
theorem not_gmComplete_tropSemiring {m : ℕ} (hm : 1 ≤ m) : ¬ GmComplete TropSemiring m :=
  (not_infCompletes_of_trop_hom (idInfHom TropSemiring) (idInfHom_injective _)).2.1 hm
theorem not_cgmComplete_tropSemiring {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ¬ CGmComplete TropSemiring n m :=
  (not_infCompletes_of_trop_hom (idInfHom TropSemiring) (idInfHom_injective _)).2.2.1 hn hm
theorem not_bgmComplete_tropSemiring {m : ℕ} (hm : 1 ≤ m) : ¬ BGmComplete TropSemiring m :=
  (not_infCompletes_of_trop_hom (idInfHom TropSemiring) (idInfHom_injective _)).2.2.2 hm
theorem not_gComplete_viterbiSemiring : ¬ GComplete ViterbiSemiring :=
  (not_infCompletes_of_trop_hom tropToViterbiInfHom tropToViterbiInfHom_injective).1
theorem not_gmComplete_viterbiSemiring {m : ℕ} (hm : 1 ≤ m) : ¬ GmComplete ViterbiSemiring m :=
  (not_infCompletes_of_trop_hom tropToViterbiInfHom tropToViterbiInfHom_injective).2.1 hm
theorem not_cgmComplete_viterbiSemiring {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ¬ CGmComplete ViterbiSemiring n m :=
  (not_infCompletes_of_trop_hom tropToViterbiInfHom tropToViterbiInfHom_injective).2.2.1 hn hm
theorem not_bgmComplete_viterbiSemiring {m : ℕ} (hm : 1 ≤ m) : ¬ BGmComplete ViterbiSemiring m :=
  (not_infCompletes_of_trop_hom tropToViterbiInfHom tropToViterbiInfHom_injective).2.2.2 hm

end TropViterbiIncompleteness

/-! ### Part 3: `InfinitarySemiring NatTrunc2`, Nullary Erratum, and `prop-complNinf` -/

section ENatIncompleteness

private lemma enatToNatTrunc2_val (x : ℕ∞) :
    (if x = 0 then (0 : NatTrunc2) else if x = 1 then 1 else ⟨2, le_rfl⟩).val =
      if x = 0 then 0 else if x = 1 then 1 else 2 := by
  split_ifs <;> rfl

/-- Semiring homomorphism `h : ℕ∞ →+* ℕ_{≤2}` sending `n ↦ min(n, 2)`. -/
def enatToNatTrunc2Hom : ℕ∞ →+* NatTrunc2 where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else ⟨2, le_rfl⟩
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    have h0 : (⊤ : ℕ∞) ≠ 0 := by decide
    have h1 : (⊤ : ℕ∞) ≠ 1 := by decide
    cases x <;> cases y
    · ext; simp [h0, h1]
    · ext; simp [NatTrunc2.add_val, h0, h1]
    · ext; simp [NatTrunc2.add_val, h0, h1]
    · ext; simp only [NatTrunc2.add_val, enatToNatTrunc2_val]; norm_cast; split_ifs <;> omega
  map_mul' x y := by
    have h0 : (⊤ : ℕ∞) ≠ 0 := by decide
    have h1 : (⊤ : ℕ∞) ≠ 1 := by decide
    cases x with
    | top => cases y with
      | top => ext; simp [h0, h1]
      | coe n => cases n with
        | zero => ext; simp [h0, h1]
        | succ k =>
          have hne : ((k + 1 : ℕ) : ℕ∞) ≠ 0 := by simp
          ext; simp only [NatTrunc2.mul_val, ENat.top_mul hne, h0, h1, hne, ↓reduceIte]
          split_ifs <;> rfl
    | coe m => cases y with
      | top => cases m with
        | zero => ext; simp [h0, h1]
        | succ k =>
          have hne : ((k + 1 : ℕ) : ℕ∞) ≠ 0 := by simp
          ext; simp only [NatTrunc2.mul_val, ENat.mul_top hne, h0, h1, hne, ↓reduceIte]
          split_ifs <;> rfl
      | coe n =>
        ext; simp only [NatTrunc2.mul_val, enatToNatTrunc2_val]; norm_cast
        rcases m with _ | _ | m <;> rcases n with _ | _ | n <;> simp

@[simp] theorem enatToNatTrunc2Hom_top : enatToNatTrunc2Hom ⊤ = ⟨2, le_rfl⟩ := by
  simp [enatToNatTrunc2Hom]

theorem enatToNatTrunc2Hom_natCast (n : ℕ) :
    enatToNatTrunc2Hom (n : ℕ∞) = trunc2Hom n := by
  ext; rw [trunc2Hom_val]
  change (if (n : ℕ∞) = 0 then (0 : NatTrunc2) else if (n : ℕ∞) = 1 then 1 else ⟨2, le_rfl⟩).val = _
  rw [enatToNatTrunc2_val]; norm_cast; split_ifs <;> omega

theorem enatToNatTrunc2Hom_val_natCast (x : NatTrunc2) : enatToNatTrunc2Hom (x.val : ℕ∞) = x := by
  have := x.le_two; rw [enatToNatTrunc2Hom_natCast]; ext; rw [trunc2Hom_val]; omega

theorem enatToNatTrunc2Hom_eq_zero_iff {x : ℕ∞} : enatToNatTrunc2Hom x = 0 ↔ x = 0 := by
  cases x with
  | top => simp [NatTrunc2.ext_iff]
  | coe n => rw [enatToNatTrunc2Hom_natCast, NatTrunc2.ext_iff, trunc2Hom_val, NatTrunc2.zero_val,
      Nat.cast_eq_zero]; omega

theorem enatToNatTrunc2Hom_le_one_iff {x : ℕ∞} : enatToNatTrunc2Hom x ≤ 1 ↔ x ≤ 1 := by
  cases x with
  | top => simp [NatTrunc2.le_iff_val_le]
  | coe n => rw [enatToNatTrunc2Hom_natCast, NatTrunc2.le_iff_val_le, trunc2Hom_val,
      NatTrunc2.one_val, Nat.cast_le_one]; omega

theorem enatToNatTrunc2Hom_eq_one_iff {x : ℕ∞} : enatToNatTrunc2Hom x = 1 ↔ x = 1 := by
  cases x with
  | top => simp [NatTrunc2.ext_iff]
  | coe n => rw [enatToNatTrunc2Hom_natCast, NatTrunc2.ext_iff, trunc2Hom_val,
      NatTrunc2.one_val, Nat.cast_eq_one]; omega

theorem enatToNatTrunc2Hom_eq_two_iff {x : ℕ∞} :
    enatToNatTrunc2Hom x = ⟨2, le_rfl⟩ ↔ (2 : ℕ∞) ≤ x := by
  cases x with
  | top => simp
  | coe n =>
    rw [enatToNatTrunc2Hom_natCast, NatTrunc2.ext_iff, trunc2Hom_val,
      show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Nat.cast_le]; dsimp only; omega

private lemma natTrunc2_cases : ∀ x : NatTrunc2, x = 0 ∨ x = 1 ∨ x = ⟨2, le_rfl⟩
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr rfl)
  | ⟨_ + 3, h⟩ => absurd h (by omega)

private lemma natTrunc2_eq_of_zero_le_one {a b : NatTrunc2} (h0 : a = 0 ↔ b = 0)
    (h1 : a ≤ 1 ↔ b ≤ 1) : a = b := by
  rcases a with ⟨va, ha⟩; rcases b with ⟨vb, hb⟩
  simp only [NatTrunc2.ext_iff, NatTrunc2.zero_val, NatTrunc2.le_iff_val_le,
    NatTrunc2.one_val] at h0 h1 ⊢; omega

private lemma enatToNatTrunc2Hom_mono {x y : ℕ∞} (h : x ≤ y) :
    enatToNatTrunc2Hom x ≤ enatToNatTrunc2Hom y := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h; rw [map_add]; exact le_self_add

private lemma enatToNatTrunc2Hom_iSup_eq {ι : Type*} {f g : ι → ℕ∞}
    (h : ∀ i, enatToNatTrunc2Hom (f i) = enatToNatTrunc2Hom (g i)) :
    enatToNatTrunc2Hom (⨆ i, f i) = enatToNatTrunc2Hom (⨆ i, g i) := by
  refine natTrunc2_eq_of_zero_le_one ?_ ?_
  · rw [enatToNatTrunc2Hom_eq_zero_iff, enatToNatTrunc2Hom_eq_zero_iff,
      ← le_zero_iff, ← le_zero_iff, iSup_le_iff, iSup_le_iff]
    exact forall_congr' fun i ↦ by
      rw [le_zero_iff, le_zero_iff, ← enatToNatTrunc2Hom_eq_zero_iff,
        ← enatToNatTrunc2Hom_eq_zero_iff, h i]
  · rw [enatToNatTrunc2Hom_le_one_iff, enatToNatTrunc2Hom_le_one_iff, iSup_le_iff, iSup_le_iff]
    exact forall_congr' fun i ↦ by
      rw [← enatToNatTrunc2Hom_le_one_iff, ← enatToNatTrunc2Hom_le_one_iff, h i]

private lemma enatToNatTrunc2Hom_isum_comp {ι : Type w} (f : ι → ℕ∞) :
    enatToNatTrunc2Hom (isum f) =
      enatToNatTrunc2Hom (isum fun i : ι ↦ ((enatToNatTrunc2Hom (f i)).val : ℕ∞)) := by
  rw [isum_enat, isum_enat]; refine enatToNatTrunc2Hom_iSup_eq fun s ↦ ?_
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (enatToNatTrunc2Hom_val_natCast _).symm

private lemma enatToNatTrunc2Hom_iprod_comp {ι : Type w} (f : ι → ℕ∞) :
    enatToNatTrunc2Hom (iprod f) =
      enatToNatTrunc2Hom (iprod fun i : ι ↦ ((enatToNatTrunc2Hom (f i)).val : ℕ∞)) := by
  rw [iprod_enat, iprod_enat]
  have hz : (∃ i, f i = 0) ↔ ∃ i, ((enatToNatTrunc2Hom (f i)).val : ℕ∞) = 0 :=
    exists_congr fun i ↦ by
      rw [← enatToNatTrunc2Hom_eq_zero_iff, Nat.cast_eq_zero, NatTrunc2.ext_iff, NatTrunc2.zero_val]
  split_ifs with h1 h2 h2; · rfl
  · exact absurd (hz.mp h1) h2
  · exact absurd (hz.mpr h2) h1
  · refine enatToNatTrunc2Hom_iSup_eq fun s ↦ ?_
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (enatToNatTrunc2Hom_val_natCast _).symm

private lemma enat_card_le_one_iff {α : Type*} : ENat.card α ≤ 1 ↔ Subsingleton α := by
  constructor
  · intro h; refine ⟨fun x y ↦ ?_⟩; by_contra hne
    have hinj : Function.Injective (fun b : Bool ↦ if b then x else y) := fun b₁ b₂ hb ↦ by
      cases b₁ <;> cases b₂ <;> simp_all [Ne.symm hne]
    have h2 : (2 : ℕ∞) ≤ ENat.card α := by
      simpa using ENat.card_le_card_of_injective hinj
    exact absurd (h2.trans h) (by decide)
  · intro _; by_cases h : Nonempty α
    · obtain ⟨a⟩ := h
      let e : α ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ a, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
      rw [ENat.card_congr e]; simp
    · have _ : IsEmpty α := not_nonempty_iff.mp h
      simp

private lemma isum_enat_natTrunc2 {ι : Type w} (f : ι → NatTrunc2) :
    enatToNatTrunc2Hom (fiberMult f 1 + 2 * fiberMult f ⟨2, le_rfl⟩) =
      enatToNatTrunc2Hom (isum fun i : ι ↦ ((f i).val : ℕ∞)) := by
  classical
  refine natTrunc2_eq_of_zero_le_one ?_ ?_
  · rw [enatToNatTrunc2Hom_eq_zero_iff, enatToNatTrunc2Hom_eq_zero_iff, add_eq_zero,
      mul_eq_zero, isum_enat]
    have hsup0 : (⨆ s : Finset ι, ∑ i ∈ s, ((f i).val : ℕ∞)) = 0 ↔
        ∀ s : Finset ι, ∑ i ∈ s, ((f i).val : ℕ∞) = 0 := by
      rw [← le_zero_iff, iSup_le_iff]; exact forall_congr' fun _ ↦ le_zero_iff
    rw [hsup0]
    have h2 : (2 : ℕ∞) ≠ 0 := by decide
    simp only [h2, false_or, fiberMult_def, ENat.card_eq_zero_iff_empty, isEmpty_subtype,
      Finset.sum_eq_zero_iff, Nat.cast_eq_zero]
    constructor
    · intro ⟨h1, h2'⟩ s i _
      rcases natTrunc2_cases (f i) with h | h | h
      · simp [h]
      · exact absurd h (h1 i)
      · exact absurd h (h2' i)
    · intro h; refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have := h {i} i (Finset.mem_singleton_self i); simp [hi] at this
      · have := h {i} i (Finset.mem_singleton_self i); simp [hi] at this
  · rw [enatToNatTrunc2Hom_le_one_iff, enatToNatTrunc2Hom_le_one_iff, isum_enat, iSup_le_iff]
    constructor
    · intro hle s
      have h2z : fiberMult f ⟨2, le_rfl⟩ = 0 := by
        by_contra hne
        have h1 : (1 : ℕ∞) ≤ fiberMult f ⟨2, le_rfl⟩ :=
          Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
        have h2 : (2 : ℕ∞) ≤ fiberMult f 1 + 2 * fiberMult f ⟨2, le_rfl⟩ :=
          le_trans (by simpa using mul_le_mul' (le_refl (2 : ℕ∞)) h1) le_add_self
        exact absurd (h2.trans hle) (by decide)
      have hsub : Subsingleton {i : ι // f i = 1} :=
        enat_card_le_one_iff.mp (by simpa [fiberMult_def] using le_trans le_self_add hle)
      have hno2 : ∀ i, f i ≠ ⟨2, le_rfl⟩ := by
        rw [fiberMult_def, ENat.card_eq_zero_iff_empty, isEmpty_subtype] at h2z; exact h2z
      by_cases hex : ∃ i ∈ s, f i = 1
      · obtain ⟨i₀, hi₀s, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro j _ hne
          rcases natTrunc2_cases (f j) with h | h | h
          · simp [h]
          · exact absurd (congrArg Subtype.val (hsub.elim ⟨j, h⟩ ⟨i₀, hi₀⟩)) hne
          · exact absurd h (hno2 j)
        · intro hni; exact absurd hi₀s hni
      · push Not at hex
        have h0 : ∑ i ∈ s, ((f i).val : ℕ∞) = 0 := Finset.sum_eq_zero fun i hi ↦ by
          rcases natTrunc2_cases (f i) with h | h | h
          · simp [h]
          · exact absurd h (hex i hi)
          · exact absurd h (hno2 i)
        simp [h0]
    · intro hle
      have h2z : fiberMult f ⟨2, le_rfl⟩ = 0 := by
        rw [fiberMult_def, ENat.card_eq_zero_iff_empty, isEmpty_subtype]; intro i hi
        have h1 := hle {i}; simp [hi] at h1
      have h1le : fiberMult f 1 ≤ 1 := by
        rw [fiberMult_def]; refine enat_card_le_one_iff.mpr ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_⟩
        apply Subtype.ext; by_contra hne
        have h1 := hle {i, j}; rw [Finset.sum_pair hne] at h1
        simp only [hi, hj, NatTrunc2.one_val, Nat.cast_one] at h1
        exact absurd h1 (by decide)
      simpa [h2z] using h1le

private lemma iprod_enat_natTrunc2 {ι : Type w} (f : ι → NatTrunc2) :
    (if fiberMult f 0 ≠ 0 then (0 : NatTrunc2)
      else if fiberMult f ⟨2, le_rfl⟩ = 0 then 1 else ⟨2, le_rfl⟩) =
      enatToNatTrunc2Hom (iprod fun i : ι ↦ ((f i).val : ℕ∞)) := by
  classical
  have hne_iff (c : NatTrunc2) : fiberMult f c ≠ 0 ↔ ∃ i, f i = c := by
    rw [fiberMult_def, ne_eq, ENat.card_eq_zero_iff_empty, not_isEmpty_iff, nonempty_subtype]
  split_ifs with h0 h2
  · obtain ⟨i, hi⟩ := (hne_iff 0).mp h0
    rw [iprod_eq_zero_of_exists_zero ⟨i, by simp [hi]⟩, map_zero]
  · have hall : ∀ i, ((f i).val : ℕ∞) = 1 := fun i ↦ by
      rcases natTrunc2_cases (f i) with h | h | h
      · exact absurd ((hne_iff 0).mpr ⟨i, h⟩) h0
      · simp [h]
      · exact absurd ((hne_iff ⟨2, le_rfl⟩).mpr ⟨i, h⟩) (not_not.mpr h2)
    rw [iprod_enat]; simp [hall]
  · obtain ⟨i₀, hi₀⟩ := (hne_iff ⟨2, le_rfl⟩).mp h2
    symm; rw [enatToNatTrunc2Hom_eq_two_iff, iprod_enat]
    rw [ite_eq_right_iff.mpr fun ⟨i, hi⟩ ↦
      False.elim (h0 ((hne_iff 0).mpr ⟨i, NatTrunc2.ext (Nat.cast_eq_zero.mp hi)⟩))]
    exact le_trans (by simp [hi₀] : (2 : ℕ∞) ≤ ∏ i ∈ ({i₀} : Finset ι), ((f i).val : ℕ∞))
      (le_iSup (fun s : Finset ι ↦ ∏ i ∈ s, ((f i).val : ℕ∞)) {i₀})

private lemma natTrunc2_univ : (Finset.univ : Finset NatTrunc2) = {0, 1, ⟨2, le_rfl⟩} := by
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact natTrunc2_cases x

private lemma natTrunc2_sum_univ {M : Type*} [AddCommMonoid M] (g : NatTrunc2 → M) :
    ∑ a : NatTrunc2, g a = g 0 + g 1 + g ⟨2, le_rfl⟩ := by
  have h01 : (0 : NatTrunc2) ∉ ({1, ⟨2, le_rfl⟩} : Finset NatTrunc2) := by decide
  have h12 : (1 : NatTrunc2) ∉ ({⟨2, le_rfl⟩} : Finset NatTrunc2) := by decide
  rw [natTrunc2_univ, Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton, add_assoc]

private lemma natTrunc2_prod_univ {M : Type*} [CommMonoid M] (g : NatTrunc2 → M) :
    ∏ a : NatTrunc2, g a = g 0 * g 1 * g ⟨2, le_rfl⟩ := by
  have h01 : (0 : NatTrunc2) ∉ ({1, ⟨2, le_rfl⟩} : Finset NatTrunc2) := by decide
  have h12 : (1 : NatTrunc2) ∉ ({⟨2, le_rfl⟩} : Finset NatTrunc2) := by decide
  rw [natTrunc2_univ, Finset.prod_insert h01, Finset.prod_insert h12,
    Finset.prod_singleton, mul_assoc]

/-- Infinitary semiring structure on `NatTrunc2 = ℕ_{≤2}` induced from `ℕ∞` via `n ↦ min(n, 2)`. -/
noncomputable instance instInfinitarySemiringNatTrunc2 : InfinitarySemiring NatTrunc2 where
  msum μ := enatToNatTrunc2Hom (μ 1 + 2 * μ ⟨2, le_rfl⟩)
  mprod μ := if μ 0 ≠ 0 then 0 else if μ ⟨2, le_rfl⟩ = 0 then 1 else ⟨2, le_rfl⟩
  msum_fin f := by
    rw [isum_enat_natTrunc2, isum_fintype, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ enatToNatTrunc2Hom_val_natCast _
  mprod_fin f := by
    rw [iprod_enat_natTrunc2, iprod_fintype, map_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ enatToNatTrunc2Hom_val_natCast _
  msum_const_zero k := by
    have h1 : (0 : NatTrunc2) ≠ 1 := by decide
    have h2 : (0 : NatTrunc2) ≠ ⟨2, le_rfl⟩ := by decide
    simp [constMult_def, h1.symm, h2.symm]
  mprod_of_zero_pos μ h0 := by simp [h0]
  msum_add μ₁ μ₂ := by
    simp only [Pi.add_apply]; rw [← map_add]; congr 1; ring
  mprod_add μ₁ μ₂ := by
    have h22 : (⟨2, le_rfl⟩ : NatTrunc2) * ⟨2, le_rfl⟩ = ⟨2, le_rfl⟩ := by ext; rfl
    simp only [Pi.add_apply, ne_eq, add_eq_zero, not_and_or]
    split_ifs <;> first | exact h22.symm | simp_all
  msum_mono_carrier h := by
    rw [isum_enat_natTrunc2, isum_enat_natTrunc2]
    exact enatToNatTrunc2Hom_mono (isum_mono fun i ↦ Nat.cast_le.mpr (h i))
  mprod_mono_carrier h := by
    rw [iprod_enat_natTrunc2, iprod_enat_natTrunc2]
    exact enatToNatTrunc2Hom_mono (iprod_mono fun i ↦ Nat.cast_le.mpr (h i))
  msum_fiber μ := by
    rw [isum_enat_natTrunc2, isum_fintype, map_sum]
    simp only [enatToNatTrunc2Hom_val_natCast]; rw [natTrunc2_sum_univ]
    have h01 : (1 : NatTrunc2) ≠ 0 := by decide
    have h02 : (⟨2, le_rfl⟩ : NatTrunc2) ≠ 0 := by decide
    have h12 : (1 : NatTrunc2) ≠ ⟨2, le_rfl⟩ := by decide
    simp only [constMult_def, h01, h02, h12, h12.symm, ↓reduceIte,
      mul_zero, add_zero, zero_add, map_zero, ← map_add]
  mprod_fiber μ := by
    rw [iprod_enat_natTrunc2, iprod_fintype, map_prod]
    simp only [enatToNatTrunc2Hom_val_natCast]; rw [natTrunc2_prod_univ]
    have h01 : (0 : NatTrunc2) ≠ 1 := by decide
    have h02 : (0 : NatTrunc2) ≠ ⟨2, le_rfl⟩ := by decide
    have h21 : (⟨2, le_rfl⟩ : NatTrunc2) ≠ 1 := by decide
    simp only [constMult_def, h01, h02, h02.symm, h21, ↓reduceIte, ne_eq, not_true_eq_false]
    split_ifs <;> simp

theorem isum_natTrunc2 {ι : Type w} (f : ι → NatTrunc2) :
    isum f = enatToNatTrunc2Hom (isum fun i : ι ↦ ((f i).val : ℕ∞)) := by
  rw [isum_def]; exact isum_enat_natTrunc2 f

theorem iprod_natTrunc2 {ι : Type w} (f : ι → NatTrunc2) :
    iprod f = enatToNatTrunc2Hom (iprod fun i : ι ↦ ((f i).val : ℕ∞)) := by
  rw [iprod_def]; exact iprod_enat_natTrunc2 f

/-- Infinitary semiring homomorphism `h : ℕ∞ → ℕ_{≤2}` sending `n ↦ min(n, 2)`. -/
noncomputable def enatToNatTrunc2InfHom : InfinitaryHom ℕ∞ NatTrunc2 where
  toRingHom := enatToNatTrunc2Hom
  map_isum_carrier' μ := by
    rw [isum_natTrunc2]; exact enatToNatTrunc2Hom_isum_comp (Sigma.fst : MultCarrier μ → ℕ∞)
  map_iprod_carrier' μ := by
    rw [iprod_natTrunc2]; exact enatToNatTrunc2Hom_iprod_comp (Sigma.fst : MultCarrier μ → ℕ∞)

@[simp] theorem enatToNatTrunc2InfHom_apply (x : ℕ∞) :
    enatToNatTrunc2InfHom x = enatToNatTrunc2Hom x := by
  rw [← InfinitaryHom.coe_toRingHom]; rfl

/-- Nullary relational vocabulary `{R₀}` with a single `0`-ary relation symbol, witnessing the
nullary-relation erratum in Proposition `prop-complNinf`. -/
@[expose] def nullaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations | 0 => Unit | _ => Empty

instance instIsRelationalNullaryLang : nullaryLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instFiniteRelationsNullaryLang : Finite (Σ k, nullaryLang.Relations k) :=
  Finite.of_equiv Unit
    ⟨fun _ ↦ ⟨0, ()⟩, fun _ ↦ (), fun _ ↦ rfl, fun ⟨k, r⟩ ↦ match k, r with | 0, () => rfl⟩

private def nullaryConstInterp (c : ℕ∞) : Interp nullaryLang ℕ ℕ∞ where
  val l := match l.arity, l.rel with | 0, () => if l.pos then c else 0

private lemma nullaryConstInterp_apply (c : ℕ∞) (p : Bool) (args : Fin 0 → ℕ) :
    nullaryConstInterp c ⟨0, (), p, args⟩ = if p then c else 0 := rfl

private lemma enatToNatTrunc2Hom_two_eq_three :
    enatToNatTrunc2Hom (2 : ℕ∞) = enatToNatTrunc2Hom (3 : ℕ∞) := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
    enatToNatTrunc2Hom_natCast, enatToNatTrunc2Hom_natCast]
  ext; rw [trunc2Hom_val, trunc2Hom_val]; rfl

private lemma swap_comp_snoc_elim0 (x y : ℕ) :
    Equiv.swap x y ∘ Fin.snoc (α := fun _ ↦ ℕ) Fin.elim0 x = Fin.snoc Fin.elim0 y :=
  funext fun i ↦ by
    cases i using Fin.lastCases with
    | last => simp only [Function.comp_apply, Fin.snoc_last, Equiv.swap_apply_left]
    | cast j => exact j.elim0

/-- Counterexample showing that Proposition `prop-complNinf` fails over vocabularies with nullary
relation symbols: over `nullaryLang`, two model-defining `ℕ∞`-interpretations on `ℕ` (partitioned
into the single infinite cell `Set.univ`) satisfy
`(h ∘ π_A, a) ≡ (h ∘ π_A, a') ≡ (h ∘ π_B, b) ≡ (h ∘ π_B, b')` for all `a, a', b, b' ∈ ℕ`, yet
`π_A⟦R₀⟧ = 2 ≠ 3 = π_B⟦R₀⟧`, so `¬ (π_A ≡ π_B)`. -/
theorem prop_complNinf_erratum_counterexample :
    ∃ (πA πB : Interp nullaryLang ℕ ℕ∞),
      πA.IsModelDefining ∧ πB.IsModelDefining ∧
      (Set.univ : Set ℕ).Infinite ∧
      (∀ a a' b b' : ℕ,
        Interp.ElemEquiv (πA.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 a)
          (πA.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 a') ∧
        Interp.ElemEquiv (πA.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 a)
          (πB.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 b) ∧
        Interp.ElemEquiv (πB.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 b)
          (πB.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 b')) ∧
      πA.eval (.lit ⟨0, (), true, Fin.elim0⟩) Fin.elim0 ≠
        πB.eval (.lit ⟨0, (), true, Fin.elim0⟩) Fin.elim0 ∧
      ¬ Interp.ElemEquiv πA Fin.elim0 πB Fin.elim0 := by
  let πA := nullaryConstInterp 2
  let πB := nullaryConstInterp 3
  have hmd (c : ℕ∞) (hc : c ≠ 0) : (nullaryConstInterp c).IsModelDefining :=
    Interp.isModelDefining_iff.mpr fun ⟨k, r, p, _⟩ ↦ match k, r with
      | 0, () => by rw [lit_neg_mk]; cases p <;> simp [nullaryConstInterp_apply, hc]
  have hmapEq : πA.mapVal enatToNatTrunc2InfHom = πB.mapVal enatToNatTrunc2InfHom :=
    DFunLike.ext _ _ fun ⟨k, r, p, _⟩ ↦ match k, r with
      | 0, () => by
        simp only [Interp.mapVal_apply, enatToNatTrunc2InfHom_apply, πA, πB,
          nullaryConstInterp_apply]
        cases p; · rfl
        · exact enatToNatTrunc2Hom_two_eq_three
  have hswap (x y : ℕ) :
      Interp.ElemEquiv (πA.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 x)
        (πA.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 y) := by
    let σ : Interp.Iso (πA.mapVal enatToNatTrunc2InfHom) (πA.mapVal enatToNatTrunc2InfHom) :=
      ⟨Equiv.swap x y, fun ⟨k, r, p, _⟩ ↦ match k, r with
        | 0, () => by simp only [Interp.mapVal_apply, lit_map_mk]; rfl⟩
    rw [Interp.elemEquiv_def]; intro φ
    have h := σ.eval_eq φ (Fin.snoc Fin.elim0 x); dsimp only [σ] at h
    rwa [swap_comp_snoc_elim0] at h
  have hne : πA.eval (.lit ⟨0, (), true, Fin.elim0⟩) Fin.elim0 ≠
      πB.eval (.lit ⟨0, (), true, Fin.elim0⟩) Fin.elim0 := by
    rw [Interp.eval_lit, Interp.eval_lit, lit_map_mk]
    simp only [πA, πB, nullaryConstInterp_apply, ↓reduceIte]; decide
  exact ⟨πA, πB, hmd 2 (by decide), hmd 3 (by decide), Set.infinite_univ,
    fun a a' b b' ↦ ⟨hswap a a', hmapEq ▸ hswap a b, hmapEq ▸ hswap b b'⟩,
    hne, fun heq ↦ hne ((Interp.elemEquiv_def _ _ _ _).mp heq (.lit ⟨0, (), true, Fin.elim0⟩))⟩

private lemma enat_isum_eq_top_of_inf_set {α : Type*} {s : Set α} (hs : s.Infinite) {f : α → ℕ∞}
    (h1 : ∀ x ∈ s, 1 ≤ f x) : isum f = ⊤ := by
  classical
  have _ : Infinite ↥s := Set.infinite_coe_iff.mpr hs
  rw [isum_enat, eq_top_iff]; refine le_of_eq_of_le ENat.iSup_natCast.symm (iSup_le fun N ↦ ?_)
  let emb : ℕ ↪ α := (Infinite.natEmbedding ↥s).trans ⟨Subtype.val, Subtype.val_injective⟩
  let T : Finset α := (Finset.range N).image emb
  have hTc : T.card = N := by rw [Finset.card_image_of_injective _ emb.injective, Finset.card_range]
  have hle : (N : ℕ∞) ≤ ∑ x ∈ T, f x :=
    (by simp [hTc] : (N : ℕ∞) = ∑ _x ∈ T, (1 : ℕ∞)).trans_le (Finset.sum_le_sum fun x hx ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact h1 _ (Infinite.natEmbedding ↥s k).2)
  exact hle.trans (le_iSup (fun u : Finset α ↦ ∑ x ∈ u, f x) T)

private lemma enat_iprod_eq_top_of_inf_set {α : Type*} {s : Set α} (hs : s.Infinite) {f : α → ℕ∞}
    (hnz : ∀ x, f x ≠ 0) (h2 : ∀ x ∈ s, (2 : ℕ∞) ≤ f x) : iprod f = ⊤ := by
  classical
  have _ : Infinite ↥s := Set.infinite_coe_iff.mpr hs
  rw [iprod_enat, ite_eq_right_iff.mpr fun ⟨x, hx⟩ ↦ absurd hx (hnz x), eq_top_iff]
  refine le_of_eq_of_le ENat.iSup_natCast.symm (iSup_le fun N ↦ ?_)
  let emb : ℕ ↪ α := (Infinite.natEmbedding ↥s).trans ⟨Subtype.val, Subtype.val_injective⟩
  let T : Finset α := (Finset.range N).image emb
  have hTc : T.card = N := by rw [Finset.card_image_of_injective _ emb.injective, Finset.card_range]
  have hle : (N : ℕ∞) ≤ ∏ x ∈ T, f x := by
    calc (N : ℕ∞) ≤ ((2 ^ N : ℕ) : ℕ∞) := Nat.cast_le.mpr Nat.lt_two_pow_self.le
      _ = ∏ _x ∈ T, (2 : ℕ∞) := by simp [hTc]
      _ ≤ ∏ x ∈ T, f x := Finset.prod_le_prod fun x hx ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact h2 _ (Infinite.natEmbedding ↥s k).2
  exact hle.trans (le_iSup (fun u : Finset α ↦ ∏ x ∈ u, f x) T)

/-- Repaired `ℕ∞` elementary-equivalence criterion (general nullary-agreement form): if `π_A, π_B`
agree on nullary literals and admit infinite partitions `{A_i}`, `{B_i}` whose cells are
`h`-elementarily equivalent for `h : ℕ∞ → ℕ_{≤2}`, then `π_A ≡ π_B`. -/
theorem prop_complNinf_of_nullary_eq {L : Language.{u, v}} {A : Type w} {B : Type w'} {I : Type*}
    {πA : Interp L A ℕ∞} {πB : Interp L B ℕ∞}
    (A_part : I → Set A) (B_part : I → Set B)
    (_hA_disj : Pairwise (Function.onFun Disjoint A_part)) (hA_univ : ⋃ i, A_part i = Set.univ)
    (_hB_disj : Pairwise (Function.onFun Disjoint B_part)) (hB_univ : ⋃ i, B_part i = Set.univ)
    (hA_inf : ∀ i, (A_part i).Infinite) (hB_inf : ∀ i, (B_part i).Infinite)
    (hequiv : ∀ i, ∀ a ∈ A_part i, ∀ b ∈ B_part i,
      Interp.ElemEquiv (πA.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 a)
        (πB.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 b))
    (hnull : ∀ l : InstLiteral L (Fin 0), πA (l.map Fin.elim0) = πB (l.map Fin.elim0)) :
    Interp.ElemEquiv πA Fin.elim0 πB Fin.elim0 := by
  classical
  have hcell_val (ψ : NNFFormula L 1) :
      ∃ v : I → NatTrunc2,
        (∀ i, ∀ a ∈ A_part i, enatToNatTrunc2Hom (πA.eval ψ (Fin.snoc Fin.elim0 a)) = v i) ∧
        (∀ i, ∀ b ∈ B_part i, enatToNatTrunc2Hom (πB.eval ψ (Fin.snoc Fin.elim0 b)) = v i) := by
    let b₀ (i : I) : B := (hB_inf i).nonempty.choose
    have hb₀ (i : I) : b₀ i ∈ B_part i := (hB_inf i).nonempty.choose_spec
    refine ⟨fun i ↦ enatToNatTrunc2Hom (πB.eval ψ (Fin.snoc Fin.elim0 (b₀ i))),
      fun i a ha ↦ ?_, fun i b hb ↦ ?_⟩
    · have h := (Interp.elemEquiv_def _ _ _ _).mp (hequiv i a ha (b₀ i) (hb₀ i)) ψ
      rw [← Interp.eval_comp enatToNatTrunc2InfHom, ← Interp.eval_comp enatToNatTrunc2InfHom] at h
      simpa only [enatToNatTrunc2InfHom_apply] using h
    · obtain ⟨a₀, ha₀⟩ := (hA_inf i).nonempty
      have h1 := (Interp.elemEquiv_def _ _ _ _).mp (hequiv i a₀ ha₀ b hb) ψ
      have h2 := (Interp.elemEquiv_def _ _ _ _).mp (hequiv i a₀ ha₀ (b₀ i) (hb₀ i)) ψ
      rw [← Interp.eval_comp enatToNatTrunc2InfHom,
        ← Interp.eval_comp enatToNatTrunc2InfHom] at h1 h2
      simpa only [enatToNatTrunc2InfHom_apply] using h1.symm.trans h2
  have hmemA (a : A) : ∃ i, a ∈ A_part i := Set.mem_iUnion.mp (hA_univ.symm ▸ Set.mem_univ a)
  have hmemB (b : B) : ∃ i, b ∈ B_part i := Set.mem_iUnion.mp (hB_univ.symm ▸ Set.mem_univ b)
  rw [Interp.elemEquiv_def]
  suffices h0 : ∀ {n : ℕ} (φ : NNFFormula L n) (hn : n = 0),
      πA.eval (hn ▸ φ) Fin.elim0 = πB.eval (hn ▸ φ) Fin.elim0 from fun φ ↦ h0 φ rfl
  intro n φ; induction φ with
  | verum => intro hn; subst hn; rw [Interp.eval_verum, Interp.eval_verum]
  | falsum => intro hn; subst hn; rw [Interp.eval_falsum, Interp.eval_falsum]
  | eq i _ => intro hn; subst hn; exact i.elim0
  | ne i _ => intro hn; subst hn; exact i.elim0
  | lit l => intro hn; subst hn; rw [Interp.eval_lit, Interp.eval_lit]; exact hnull l
  | disj _ _ ih₁ ih₂ => intro hn; subst hn; simp [ih₁ rfl, ih₂ rfl]
  | conj _ _ ih₁ ih₂ => intro hn; subst hn; simp [ih₁ rfl, ih₂ rfl]
  | ex ψ _ =>
    intro hn; subst hn; rw [Interp.eval_ex, Interp.eval_ex]
    obtain ⟨v, hvA, hvB⟩ := hcell_val ψ
    by_cases hall0 : ∀ i, v i = 0
    · have hA0 (a : A) : πA.eval ψ (Fin.snoc Fin.elim0 a) = 0 := by
        obtain ⟨i, hi⟩ := hmemA a
        exact enatToNatTrunc2Hom_eq_zero_iff.mp ((hvA i a hi).trans (hall0 i))
      have hB0 (b : B) : πB.eval ψ (Fin.snoc Fin.elim0 b) = 0 := by
        obtain ⟨i, hi⟩ := hmemB b
        exact enatToNatTrunc2Hom_eq_zero_iff.mp ((hvB i b hi).trans (hall0 i))
      simp [hA0, hB0]
    · push Not at hall0; obtain ⟨i, hi⟩ := hall0
      have hAtop := enat_isum_eq_top_of_inf_set (hA_inf i) fun a ha ↦ Order.one_le_iff_pos.mpr <|
        pos_iff_ne_zero.mpr fun h0 ↦
          hi ((hvA i a ha).symm.trans (enatToNatTrunc2Hom_eq_zero_iff.mpr h0))
      have hBtop := enat_isum_eq_top_of_inf_set (hB_inf i) fun b hb ↦ Order.one_le_iff_pos.mpr <|
        pos_iff_ne_zero.mpr fun h0 ↦
          hi ((hvB i b hb).symm.trans (enatToNatTrunc2Hom_eq_zero_iff.mpr h0))
      exact hAtop.trans hBtop.symm
  | all ψ _ =>
    intro hn; subst hn; rw [Interp.eval_all, Interp.eval_all]
    obtain ⟨v, hvA, hvB⟩ := hcell_val ψ
    by_cases hex0 : ∃ i, v i = 0
    · obtain ⟨i, hi⟩ := hex0
      obtain ⟨a₀, ha₀⟩ := (hA_inf i).nonempty; obtain ⟨b₀, hb₀⟩ := (hB_inf i).nonempty
      have hzA := enatToNatTrunc2Hom_eq_zero_iff.mp ((hvA i a₀ ha₀).trans hi)
      have hzB := enatToNatTrunc2Hom_eq_zero_iff.mp ((hvB i b₀ hb₀).trans hi)
      rw [iprod_eq_zero_of_exists_zero ⟨a₀, hzA⟩, iprod_eq_zero_of_exists_zero ⟨b₀, hzB⟩]
    · push Not at hex0
      have hnzA (a : A) : πA.eval ψ (Fin.snoc Fin.elim0 a) ≠ 0 := fun h0 ↦ by
        obtain ⟨i, hi⟩ := hmemA a
        exact hex0 i ((hvA i a hi).symm.trans (enatToNatTrunc2Hom_eq_zero_iff.mpr h0))
      have hnzB (b : B) : πB.eval ψ (Fin.snoc Fin.elim0 b) ≠ 0 := fun h0 ↦ by
        obtain ⟨i, hi⟩ := hmemB b
        exact hex0 i ((hvB i b hi).symm.trans (enatToNatTrunc2Hom_eq_zero_iff.mpr h0))
      by_cases hall1 : ∀ i, v i = 1
      · have hA1 (a : A) : πA.eval ψ (Fin.snoc Fin.elim0 a) = 1 := by
          obtain ⟨i, hi⟩ := hmemA a
          exact enatToNatTrunc2Hom_eq_one_iff.mp ((hvA i a hi).trans (hall1 i))
        have hB1 (b : B) : πB.eval ψ (Fin.snoc Fin.elim0 b) = 1 := by
          obtain ⟨i, hi⟩ := hmemB b
          exact enatToNatTrunc2Hom_eq_one_iff.mp ((hvB i b hi).trans (hall1 i))
        rw [iprod_enat, iprod_enat]; simp [hA1, hB1]
      · push Not at hall1; obtain ⟨i, hi1⟩ := hall1
        have hi2 : v i = ⟨2, le_rfl⟩ :=
          ((natTrunc2_cases (v i)).resolve_left (hex0 i)).resolve_left hi1
        have hAtop := enat_iprod_eq_top_of_inf_set (hA_inf i) hnzA fun a ha ↦
          enatToNatTrunc2Hom_eq_two_iff.mp ((hvA i a ha).trans hi2)
        have hBtop := enat_iprod_eq_top_of_inf_set (hB_inf i) hnzB fun b hb ↦
          enatToNatTrunc2Hom_eq_two_iff.mp ((hvB i b hb).trans hi2)
        exact hAtop.trans hBtop.symm

/-- Repaired `ℕ∞` elementary-equivalence criterion over any vocabulary without nullary relation
symbols (`[IsEmpty (L.Relations 0)]`). -/
theorem prop_complNinf {L : Language.{u, v}} [IsEmpty (L.Relations 0)]
    {A : Type w} {B : Type w'} {I : Type*} {πA : Interp L A ℕ∞} {πB : Interp L B ℕ∞}
    (A_part : I → Set A) (B_part : I → Set B)
    (hA_disj : Pairwise (Function.onFun Disjoint A_part)) (hA_univ : ⋃ i, A_part i = Set.univ)
    (hB_disj : Pairwise (Function.onFun Disjoint B_part)) (hB_univ : ⋃ i, B_part i = Set.univ)
    (hA_inf : ∀ i, (A_part i).Infinite) (hB_inf : ∀ i, (B_part i).Infinite)
    (hequiv : ∀ i, ∀ a ∈ A_part i, ∀ b ∈ B_part i,
      Interp.ElemEquiv (πA.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 a)
        (πB.mapVal enatToNatTrunc2InfHom) (Fin.snoc Fin.elim0 b)) :
    Interp.ElemEquiv πA Fin.elim0 πB Fin.elim0 :=
  prop_complNinf_of_nullary_eq A_part B_part hA_disj hA_univ hB_disj hB_univ hA_inf hB_inf hequiv
    fun ⟨k, r, _, args⟩ ↦ match k with
      | 0 => isEmptyElim r
      | _ + 1 => (args 0).elim0

/-! ### Part 4: Infinitary Incompleteness on `ℕ∞` and Extensions -/

/-- First `ℕ∞`-interpretation in Corollary `cor-complNinf`: `R(a) = 2`, `¬R(a) = 0`. -/
def complNinfInterpA : Interp monadicLang ℕ ℕ∞ where
  val l := match l.arity, l.rel with | 1, () => if l.pos then 2 else 0

/-- Second `ℕ∞`-interpretation in Corollary `cor-complNinf`: `R(b) = 3`, `¬R(b) = 0`. -/
def complNinfInterpB : Interp monadicLang ℕ ℕ∞ where
  val l := match l.arity, l.rel with | 1, () => if l.pos then 3 else 0

@[simp] theorem complNinfInterpA_apply_true (args : Fin 1 → ℕ) :
    complNinfInterpA ⟨1, (), true, args⟩ = 2 := by rfl
@[simp] theorem complNinfInterpA_apply_false (args : Fin 1 → ℕ) :
    complNinfInterpA ⟨1, (), false, args⟩ = 0 := by rfl
@[simp] theorem complNinfInterpB_apply_true (args : Fin 1 → ℕ) :
    complNinfInterpB ⟨1, (), true, args⟩ = 3 := by rfl
@[simp] theorem complNinfInterpB_apply_false (args : Fin 1 → ℕ) :
    complNinfInterpB ⟨1, (), false, args⟩ = 0 := by rfl

theorem complNinfInterpA_isModelDefining : complNinfInterpA.IsModelDefining :=
  Interp.isModelDefining_iff.mpr fun ⟨k, r, p, _⟩ ↦ match k, r with
    | 1, () => by rw [lit_neg_mk]; cases p <;> simp

theorem complNinfInterpB_isModelDefining : complNinfInterpB.IsModelDefining :=
  Interp.isModelDefining_iff.mpr fun ⟨k, r, p, _⟩ ↦ match k, r with
    | 1, () => by rw [lit_neg_mk]; cases p <;> simp

theorem not_efWin_one_complNinf :
    ¬ EFWin 1 complNinfInterpA Fin.elim0 complNinfInterpB Fin.elim0 := fun hw ↦ by
  obtain ⟨y, hy⟩ := ((efWin_succ 0 _ _ _ _).mp hw).2.1 0
  have hl := (Interp.localIso_iff.mp ((efWin_zero _ _ _ _).mp hy)).2 ⟨1, (), true, fun _ ↦ 0⟩
  rw [lit_map_mk, lit_map_mk] at hl; simp at hl

/-- Elementary equivalence `complNinfInterpA ≡ complNinfInterpB` via `prop_complNinf`. -/
theorem complNinf_elemEquiv :
    Interp.ElemEquiv complNinfInterpA Fin.elim0 complNinfInterpB Fin.elim0 := by
  have _ : IsEmpty (monadicLang.Relations 0) := inferInstanceAs (IsEmpty Empty)
  refine prop_complNinf (I := Unit) (fun _ ↦ Set.univ) (fun _ ↦ Set.univ)
    (fun _ _ h ↦ absurd rfl h) (Set.iUnion_const _) (fun _ _ h ↦ absurd rfl h) (Set.iUnion_const _)
    (fun _ ↦ Set.infinite_univ) (fun _ ↦ Set.infinite_univ) fun _ a _ b _ ↦ ?_
  let σ : Interp.Iso (complNinfInterpA.mapVal enatToNatTrunc2InfHom)
      (complNinfInterpB.mapVal enatToNatTrunc2InfHom) :=
    ⟨Equiv.swap a b, fun ⟨k, r, p, _⟩ ↦ match k, r with
      | 1, () => by
        cases p
        · simp [lit_map_mk]
        · simp only [Interp.mapVal_apply, enatToNatTrunc2InfHom_apply, lit_map_mk,
            complNinfInterpA_apply_true, complNinfInterpB_apply_true]
          exact enatToNatTrunc2Hom_two_eq_three⟩
  rw [Interp.elemEquiv_def]; intro φ
  have h := σ.eval_eq φ (Fin.snoc Fin.elim0 a); dsimp only [σ] at h
  rwa [swap_comp_snoc_elim0] at h

/-- Infinitary incompleteness on `ℕ∞`: there are model-defining `ℕ∞`-interpretations `π_A, π_B`
with `π_A ≡ π_B` on which Spoiler wins `G_1`. -/
theorem cor_complNinf :
    ∃ (πA πB : Interp monadicLang ℕ ℕ∞),
      πA.IsModelDefining ∧ πB.IsModelDefining ∧
      Interp.ElemEquiv πA Fin.elim0 πB Fin.elim0 ∧ ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0 :=
  ⟨complNinfInterpA, complNinfInterpB, complNinfInterpA_isModelDefining,
    complNinfInterpB_isModelDefining, complNinf_elemEquiv, not_efWin_one_complNinf⟩

/-- Completeness of `G`, `G_m`, `CG_m^n`, and `BG_m` fails on any infinitary semiring `S` receiving
an injective infinitary homomorphism from `ℕ∞` (e.g. containing `ℕ∞` as a subsemiring). -/
theorem not_infCompletes_of_injective_enat_hom {S : Type s} [InfinitarySemiring S]
    (h : InfinitaryHom ℕ∞ S) (hinj : Function.Injective h) :
    ¬ GComplete S ∧ (∀ {m : ℕ}, 1 ≤ m → ¬ GmComplete S m) ∧
      (∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ¬ CGmComplete S n m) ∧
      (∀ {m : ℕ}, 1 ≤ m → ¬ BGmComplete S m) :=
  not_infCompletes_of_injective_hom h hinj complNinfInterpA_isModelDefining
    complNinfInterpB_isModelDefining complNinf_elemEquiv not_efWin_one_complNinf

theorem not_gComplete_enat : ¬ GComplete ℕ∞ :=
  (not_infCompletes_of_injective_enat_hom (idInfHom ℕ∞) (idInfHom_injective _)).1

theorem not_gmComplete_enat {m : ℕ} (hm : 1 ≤ m) : ¬ GmComplete ℕ∞ m :=
  (not_infCompletes_of_injective_enat_hom (idInfHom ℕ∞) (idInfHom_injective _)).2.1 hm

theorem not_cgmComplete_enat {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : ¬ CGmComplete ℕ∞ n m :=
  (not_infCompletes_of_injective_enat_hom (idInfHom ℕ∞) (idInfHom_injective _)).2.2.1 hn hm

theorem not_bgmComplete_enat {m : ℕ} (hm : 1 ≤ m) : ¬ BGmComplete ℕ∞ m :=
  (not_infCompletes_of_injective_enat_hom (idInfHom ℕ∞) (idInfHom_injective _)).2.2.2 hm

end ENatIncompleteness

end Papers.arxiv_2308_04910
