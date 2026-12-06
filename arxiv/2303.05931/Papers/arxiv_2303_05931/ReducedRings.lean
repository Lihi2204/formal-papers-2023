module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adlifard, Sh. Niknejad, R. Nikandish,
   "Metric dimension in a prime ideal sum graph of a commutative ring", arXiv:2303.05931v1,
   https://arxiv.org/abs/2303.05931v1, DOI: https://doi.org/10.1142/s0219498825501300. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Papers.arxiv_2303_05931.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Metric Dimension of Prime Ideal Sum Graphs of Reduced Rings

This module formalizes Section 2 of Adlifard, Niknejad, and Nikandish (arXiv:2303.05931v1):
- Connectedness and diameter bound `≤ 4` for `PIS(R)` (except products of two fields);
- Lemma 2.1 (`main.tex:162-174`): `PIS(R)` has finite metric dimension iff `R` has finitely
  many ideals;
- Structure theorem for reduced rings with finitely many ideals (finite direct product of fields);
- Exact metric dimension of `PIS(F₁ × ⋯ × Fₙ)` for `n = 3` (Figure 1) and `n ≥ 4` (Claims 1–2);
- Theorem 2.1 (`main.tex:178-185`): metric dimension of `PIS(R)` for a reduced ring `R` with
  finite metric dimension in terms of the number of maximal ideals of `R`.
-/

namespace Papers.arxiv_2303_05931

public section

universe u

open SimpleGraph

/-! ### Connectedness and diameter bound -/

/-- A commutative ring `R` is a direct product of two fields if there exist fields `F₁, F₂`
(in the same universe as `R`) and a ring isomorphism `R ≃+* F₁ × F₂`. -/
def IsProductOfTwoFields (R : Type u) [CommRing R] : Prop :=
  ∃ (F₁ F₂ : Type u) (_ : Field F₁) (_ : Field F₂), Nonempty (R ≃+* F₁ × F₂)

/-- Definitional expansion of `IsProductOfTwoFields`. -/
theorem isProductOfTwoFields_def (R : Type u) [CommRing R] :
    IsProductOfTwoFields R ↔
      ∃ (F₁ F₂ : Type u) (_ : Field F₁) (_ : Field F₂), Nonempty (R ≃+* F₁ × F₂) :=
  Iff.rfl

private def twoFieldFamily {F₁ F₂ : Type u} : Fin 2 → Type u
  | ⟨0, _⟩ => F₁
  | ⟨1, _⟩ => F₂

private instance instFieldTwoFieldFamily {F₁ F₂ : Type u} [Field F₁] [Field F₂] :
    ∀ i : Fin 2, Field (twoFieldFamily (F₁ := F₁) (F₂ := F₂) i)
  | ⟨0, _⟩ => inferInstanceAs (Field F₁)
  | ⟨1, _⟩ => inferInstanceAs (Field F₂)

private def prodRingEquivPiTwo {F₁ F₂ : Type u} [Field F₁] [Field F₂] :
    F₁ × F₂ ≃+* ∀ i : Fin 2, twoFieldFamily (F₁ := F₁) (F₂ := F₂) i where
  toFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  invFun f := (f ⟨0, by decide⟩, f ⟨1, by decide⟩)
  left_inv _ := rfl
  right_inv f := by
    funext i
    fin_cases i <;> rfl
  map_mul' _ _ := by
    funext i
    fin_cases i <;> rfl
  map_add' _ _ := by
    funext i
    fin_cases i <;> rfl

/-- Coordinatewise characterization of adjacency in `PIS(∀ i, F i)` when every `F i` is a field. -/
private lemma pi_fields_adj_iff {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    (I J : NonTrivialIdeal (∀ i, F i)) :
    (primeIdealSumGraph (∀ i, F i)).Adj I J ↔
      I ≠ J ∧ ∃ k : Fin n,
        piIdealEquiv F I.1 k = ⊥ ∧ piIdealEquiv F J.1 k = ⊥ ∧
        ∀ j, j ≠ k → piIdealEquiv F I.1 j = ⊤ ∨ piIdealEquiv F J.1 j = ⊤ := by
  rw [pi_primeIdealSumGraph_adj_iff]
  refine and_congr_right fun _ ↦ exists_congr fun k ↦ ?_
  have hprime : (piIdealEquiv F I.1 k ⊔ piIdealEquiv F J.1 k).IsPrime ↔
      piIdealEquiv F I.1 k = ⊥ ∧ piIdealEquiv F J.1 k = ⊥ := by
    constructor
    · intro hp
      rcases Ideal.eq_bot_or_top (piIdealEquiv F I.1 k ⊔ piIdealEquiv F J.1 k) with hbot | htop
      · exact sup_eq_bot_iff.mp hbot
      · exact (hp.ne_top htop).elim
    · rintro ⟨hI, hJ⟩
      rw [hI, hJ, bot_sup_eq]
      exact ⟨bot_ne_top, fun {a b} hab ↦ by simpa using mul_eq_zero.mp (Ideal.mem_bot.mp hab)⟩
  have htop : ∀ j, j ≠ k →
      (piIdealEquiv F I.1 j ⊔ piIdealEquiv F J.1 j = ⊤ ↔
        piIdealEquiv F I.1 j = ⊤ ∨ piIdealEquiv F J.1 j = ⊤) := by
    intro j _
    constructor
    · intro h
      rcases Ideal.eq_bot_or_top (piIdealEquiv F I.1 j) with hI | hI
      · rcases Ideal.eq_bot_or_top (piIdealEquiv F J.1 j) with hJ | hJ
        · rw [hI, hJ, bot_sup_eq] at h
          exact (bot_ne_top h).elim
        · exact Or.inr hJ
      · exact Or.inl hI
    · rintro (hI | hJ)
      · rw [hI, top_sup_eq]
      · rw [hJ, sup_top_eq]
  rw [hprime, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun j ↦ imp_congr_right (htop j)

/-- For a direct product of two fields, `PIS(R)` is disconnected (it consists of two isolated
vertices). -/
theorem not_connected_primeIdealSumGraph_of_isProductOfTwoFields {R : Type u} [CommRing R]
    (h : IsProductOfTwoFields R) :
    ¬(primeIdealSumGraph R).Connected := by
  rcases h with ⟨F₁, F₂, _, _, ⟨e⟩⟩
  let F := twoFieldFamily (F₁ := F₁) (F₂ := F₂)
  let e' : R ≃+* ∀ i : Fin 2, F i := e.trans prodRingEquivPiTwo
  intro hconn
  have hconnPi : (primeIdealSumGraph (∀ i : Fin 2, F i)).Connected :=
    (ringEquivPrimeIdealSumGraphIso e').connected_iff.mp hconn
  let f₀ : ∀ i : Fin 2, Ideal (F i) := fun i ↦ if i = 0 then ⊥ else ⊤
  let f₁ : ∀ i : Fin 2, Ideal (F i) := fun i ↦ if i = 1 then ⊥ else ⊤
  have hv₀_val : ∀ i : Fin 2, piIdealEquiv F ((piIdealEquiv F).symm f₀) i = f₀ i :=
    fun i ↦ congrFun ((piIdealEquiv F).apply_symm_apply f₀) i
  have hv₁_val : ∀ i : Fin 2, piIdealEquiv F ((piIdealEquiv F).symm f₁) i = f₁ i :=
    fun i ↦ congrFun ((piIdealEquiv F).apply_symm_apply f₁) i
  let v₀ : NonTrivialIdeal (∀ i : Fin 2, F i) :=
    ⟨(piIdealEquiv F).symm f₀,
      fun hbot ↦ by
        have h1 := congrArg (fun I ↦ piIdealEquiv F I 1) hbot
        rw [hv₀_val 1, map_bot, Pi.bot_apply] at h1
        simp [f₀] at h1,
      fun htop ↦ by
        have h0 := congrArg (fun I ↦ piIdealEquiv F I 0) htop
        rw [hv₀_val 0, map_top (piIdealEquiv F), Pi.top_apply] at h0
        simp [f₀] at h0⟩
  let v₁ : NonTrivialIdeal (∀ i : Fin 2, F i) :=
    ⟨(piIdealEquiv F).symm f₁,
      fun hbot ↦ by
        have h0 := congrArg (fun I ↦ piIdealEquiv F I 0) hbot
        rw [hv₁_val 0, map_bot, Pi.bot_apply] at h0
        simp [f₁] at h0,
      fun htop ↦ by
        have h1 := congrArg (fun I ↦ piIdealEquiv F I 1) htop
        rw [hv₁_val 1, map_top (piIdealEquiv F), Pi.top_apply] at h1
        simp [f₁] at h1⟩
  have hne : v₀ ≠ v₁ := by
    intro heq
    have h0 := congrArg (fun I : NonTrivialIdeal (∀ i : Fin 2, F i) ↦ piIdealEquiv F I.1 0) heq
    change piIdealEquiv F ((piIdealEquiv F).symm f₀) 0 =
      piIdealEquiv F ((piIdealEquiv F).symm f₁) 0 at h0
    rw [hv₀_val 0, hv₁_val 0] at h0
    simp [f₀, f₁] at h0
  have hno_adj : ∀ w, ¬(primeIdealSumGraph (∀ i : Fin 2, F i)).Adj v₀ w := by
    intro w hadj
    rcases (pi_fields_adj_iff F v₀ w).mp hadj with ⟨hwne, k, hv₀k, hwk, _⟩
    have hk0 : k = 0 := by
      fin_cases k
      · rfl
      · change piIdealEquiv F ((piIdealEquiv F).symm f₀) 1 = ⊥ at hv₀k
        rw [hv₀_val 1] at hv₀k
        simp [f₀] at hv₀k
    subst hk0
    have hw1 : piIdealEquiv F w.1 1 = ⊤ := by
      rcases Ideal.eq_bot_or_top (piIdealEquiv F w.1 1) with hbot | htop
      · exfalso
        apply w.2.1
        apply (piIdealEquiv F).injective
        funext i
        rw [map_bot, Pi.bot_apply]
        fin_cases i
        · exact hwk
        · exact hbot
      · exact htop
    apply hwne
    apply Subtype.ext
    apply (piIdealEquiv F).injective
    funext i
    change piIdealEquiv F ((piIdealEquiv F).symm f₀) i = piIdealEquiv F w.1 i
    rw [hv₀_val i]
    fin_cases i
    · simpa [f₀] using hwk.symm
    · simpa [f₀] using hw1.symm
  have hreach : ∀ {u v : NonTrivialIdeal (∀ i : Fin 2, F i)},
      (primeIdealSumGraph (∀ i : Fin 2, F i)).Walk u v → u = v₀ → v = v₁ → False := by
    intro u v p hu hv
    cases p with
    | nil => exact hne (hu.symm.trans hv)
    | cons hadj _ => exact hno_adj _ (hu ▸ hadj)
  obtain ⟨p⟩ := hconnPi.preconnected v₀ v₁
  exact hreach p rfl rfl

/-- If `R` is not a direct product of two fields, then any two vertices of `PIS(R)` have
extended distance at most `4`. -/
theorem edist_le_four_of_not_isProductOfTwoFields {R : Type u} [CommRing R]
    (h : ¬IsProductOfTwoFields R) (u v : NonTrivialIdeal R) :
    (primeIdealSumGraph R).edist u v ≤ 4 := by
  obtain ⟨M₁, hM₁, huM₁⟩ := Ideal.exists_le_maximal u.1 u.2.2
  obtain ⟨M₂, hM₂, hvM₂⟩ := Ideal.exists_le_maximal v.1 v.2.2
  have hM₁_bot : M₁ ≠ ⊥ := fun hbot ↦ u.2.1 (le_antisymm (hbot ▸ huM₁) bot_le)
  have hM₂_bot : M₂ ≠ ⊥ := fun hbot ↦ v.2.1 (le_antisymm (hbot ▸ hvM₂) bot_le)
  let m₁ : NonTrivialIdeal R := ⟨M₁, hM₁_bot, hM₁.ne_top⟩
  let m₂ : NonTrivialIdeal R := ⟨M₂, hM₂_bot, hM₂.ne_top⟩
  have hu_le : (primeIdealSumGraph R).edist u m₁ ≤ 1 := by
    by_cases heq : u = m₁
    · rw [heq, SimpleGraph.edist_self]; exact bot_le
    · have hadj : (primeIdealSumGraph R).Adj u m₁ := by
        rw [primeIdealSumGraph_adj]
        refine ⟨heq, ?_⟩
        change (u.1 ⊔ M₁).IsPrime
        rw [sup_eq_right.mpr huM₁]
        exact hM₁.isPrime
      rw [(edist_eq_one_iff_adj (primeIdealSumGraph R)).mpr hadj]
  have hv_le : (primeIdealSumGraph R).edist m₂ v ≤ 1 := by
    by_cases heq : m₂ = v
    · rw [heq, SimpleGraph.edist_self]; exact bot_le
    · have hadj : (primeIdealSumGraph R).Adj m₂ v := by
        rw [primeIdealSumGraph_adj]
        refine ⟨heq, ?_⟩
        change (M₂ ⊔ v.1).IsPrime
        rw [sup_eq_left.mpr hvM₂]
        exact hM₂.isPrime
      rw [(edist_eq_one_iff_adj (primeIdealSumGraph R)).mpr hadj]
  by_cases hM : M₁ = M₂
  · have hm : m₁ = m₂ := Subtype.ext hM
    calc (primeIdealSumGraph R).edist u v
        ≤ (primeIdealSumGraph R).edist u m₁ + (primeIdealSumGraph R).edist m₁ v :=
          SimpleGraph.edist_triangle
      _ = (primeIdealSumGraph R).edist u m₁ + (primeIdealSumGraph R).edist m₂ v := by rw [hm]
      _ ≤ 1 + 1 := add_le_add hu_le hv_le
      _ ≤ 4 := by norm_num
  · have hinf_bot : M₁ ⊓ M₂ ≠ ⊥ := by
      intro hbot
      apply h
      have hcop : IsCoprime M₁ M₂ :=
        Ideal.isCoprime_iff_sup_eq.mpr (hM₁.coprime_of_ne hM₂ hM)
      let e₁ : R ≃+* R ⧸ (⊥ : Ideal R) := (RingEquiv.quotientBot R).symm
      let e₂ : R ⧸ (⊥ : Ideal R) ≃+* R ⧸ (M₁ ⊓ M₂) := Ideal.quotEquivOfEq hbot.symm
      let e₃ : R ⧸ (M₁ ⊓ M₂) ≃+* (R ⧸ M₁) × (R ⧸ M₂) :=
        Ideal.quotientInfEquivQuotientProd M₁ M₂ hcop
      have : M₁.IsMaximal := hM₁
      have : M₂.IsMaximal := hM₂
      exact ⟨R ⧸ M₁, R ⧸ M₂, Ideal.Quotient.field M₁, Ideal.Quotient.field M₂,
        ⟨(e₁.trans e₂).trans e₃⟩⟩
    have hinf_top : M₁ ⊓ M₂ ≠ ⊤ := fun htop ↦
      hM₁.ne_top (top_le_iff.mp (htop.symm.trans_le inf_le_left))
    let w : NonTrivialIdeal R := ⟨M₁ ⊓ M₂, hinf_bot, hinf_top⟩
    have hwm₁ : m₁ ≠ w := by
      intro heq
      have h1 : M₁ = M₁ ⊓ M₂ := congrArg Subtype.val heq
      have hle : M₁ ≤ M₂ := h1 ▸ inf_le_right
      exact hM (hM₁.eq_of_le hM₂.ne_top hle)
    have hwm₂ : w ≠ m₂ := by
      intro heq
      have h1 : M₁ ⊓ M₂ = M₂ := congrArg Subtype.val heq
      have hle : M₂ ≤ M₁ := h1.symm ▸ inf_le_left
      exact hM (hM₂.eq_of_le hM₁.ne_top hle).symm
    have hadj₁ : (primeIdealSumGraph R).Adj m₁ w := by
      rw [primeIdealSumGraph_adj]
      refine ⟨hwm₁, ?_⟩
      change (M₁ ⊔ (M₁ ⊓ M₂)).IsPrime
      rw [sup_eq_left.mpr inf_le_left]
      exact hM₁.isPrime
    have hadj₂ : (primeIdealSumGraph R).Adj w m₂ := by
      rw [primeIdealSumGraph_adj]
      refine ⟨hwm₂, ?_⟩
      change ((M₁ ⊓ M₂) ⊔ M₂).IsPrime
      rw [sup_eq_right.mpr inf_le_right]
      exact hM₂.isPrime
    have hm_le : (primeIdealSumGraph R).edist m₁ m₂ ≤ 2 :=
      edist_le_two_of_exists_adj (primeIdealSumGraph R) hadj₁ hadj₂
    calc (primeIdealSumGraph R).edist u v
        ≤ (primeIdealSumGraph R).edist u m₁ + (primeIdealSumGraph R).edist m₁ v :=
          SimpleGraph.edist_triangle
      _ ≤ (primeIdealSumGraph R).edist u m₁ +
          ((primeIdealSumGraph R).edist m₁ m₂ + (primeIdealSumGraph R).edist m₂ v) :=
          add_le_add le_rfl SimpleGraph.edist_triangle
      _ ≤ 1 + (2 + 1) := add_le_add hu_le (add_le_add hm_le hv_le)
      _ = 4 := by norm_num

/-- Characterization of connectedness of `PIS(R)` (when `PIS(R)` has at least one vertex):
`PIS(R)` is connected if and only if `R` is not a direct product of two fields. -/
theorem connected_primeIdealSumGraph_iff {R : Type u} [CommRing R]
    [Nonempty (NonTrivialIdeal R)] :
    (primeIdealSumGraph R).Connected ↔ ¬IsProductOfTwoFields R := by
  constructor
  · intro hconn hprod
    exact not_connected_primeIdealSumGraph_of_isProductOfTwoFields hprod hconn
  · intro hnot
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    exact (SimpleGraph.edist_ne_top_iff_reachable).mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top 4)
        (edist_le_four_of_not_isProductOfTwoFields hnot u v))

/-! ### Lemma 2.1: Finite metric dimension iff finitely many ideals -/

private lemma finite_ideal_of_field (F : Type*) [Field F] : Finite (Ideal F) := by
  refine Finite.of_surjective (fun b : Bool ↦ if b then (⊤ : Ideal F) else ⊥) fun I ↦ ?_
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private def idealEquivOfRingEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Ideal R ≃ Ideal S where
  toFun := Ideal.map e.toRingHom
  invFun := Ideal.map e.symm.toRingHom
  left_inv I := by simp [Ideal.map_map]
  right_inv J := by simp [Ideal.map_map]

/-- **Lemma 2.1** (`main.tex:162-174`): For any commutative unital ring `R`, `PIS(R)` has
finite metric dimension if and only if `R` has only finitely many ideals. -/
theorem lemma_2_1_hasFiniteMetricDim_iff_finite_ideal {R : Type u} [CommRing R] :
    HasFiniteMetricDim (primeIdealSumGraph R) ↔ Finite (Ideal R) := by
  constructor
  · intro hfin
    by_cases hprod : IsProductOfTwoFields R
    · rcases hprod with ⟨F₁, F₂, _, _, ⟨e⟩⟩
      let F := twoFieldFamily (F₁ := F₁) (F₂ := F₂)
      let e' : R ≃+* ∀ i : Fin 2, F i := e.trans prodRingEquivPiTwo
      have : ∀ i : Fin 2, Finite (Ideal (F i)) := fun i ↦ finite_ideal_of_field (F i)
      have : Finite (Ideal (∀ i : Fin 2, F i)) :=
        Finite.of_equiv (∀ i : Fin 2, Ideal (F i)) (piIdealEquiv F).symm.toEquiv
      exact Finite.of_equiv (Ideal (∀ i : Fin 2, F i)) (idealEquivOfRingEquiv e').symm
    · rcases (hasFiniteMetricDim_def _).mp hfin with ⟨W, hW⟩
      let φ : NonTrivialIdeal R → ({w : NonTrivialIdeal R // w ∈ W} → Fin 5) := fun I w ↦
        ⟨((primeIdealSumGraph R).edist w.1 I).toNat, by
          have hle := edist_le_four_of_not_isProductOfTwoFields hprod w.1 I
          have h4 : ((primeIdealSumGraph R).edist w.1 I).toNat ≤ 4 := by
            have := ENat.toNat_le_toNat hle (ENat.natCast_ne_top 4)
            simpa using this
          omega⟩
      have hinj : Function.Injective φ := by
        intro I J hIJ
        apply ((primeIdealSumGraph R).isMetricGenerator_iff (W : Set _)).mp hW
        intro w hw
        have hnat : ((primeIdealSumGraph R).edist w I).toNat =
            ((primeIdealSumGraph R).edist w J).toNat :=
          congrArg Fin.val (congrFun hIJ ⟨w, hw⟩)
        have hItop : (primeIdealSumGraph R).edist w I ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top 4)
            (edist_le_four_of_not_isProductOfTwoFields hprod w I)
        have hJtop : (primeIdealSumGraph R).edist w J ≠ ⊤ :=
          ne_top_of_le_ne_top (ENat.natCast_ne_top 4)
            (edist_le_four_of_not_isProductOfTwoFields hprod w J)
        rw [← ENat.natCast_toNat hItop, ← ENat.natCast_toNat hJtop, hnat]
      have : Finite (NonTrivialIdeal R) := Finite.of_injective φ hinj
      classical
      let ψ : Ideal R → Option (Option (NonTrivialIdeal R)) := fun I ↦
        if h0 : I = ⊥ then none
        else if h1 : I = ⊤ then some none
        else some (some ⟨I, h0, h1⟩)
      have hψ : Function.Injective ψ := by
        intro I J hIJ
        dsimp only [ψ] at hIJ
        by_cases hI0 : I = ⊥ <;> by_cases hJ0 : J = ⊥ <;>
        by_cases hI1 : I = ⊤ <;> by_cases hJ1 : J = ⊤ <;>
        simp_all
      exact Finite.of_injective ψ hψ
  · intro _
    exact hasFiniteMetricDim_of_finite (primeIdealSumGraph R)

/-! ### Reduced rings with finitely many ideals -/

/-- A reduced commutative ring with finitely many ideals is isomorphic to the direct product
of the residue fields at its maximal ideals (`[ati, Theorem 8.7]`). -/
theorem ringEquiv_pi_quotient_maximal_of_isReduced_finite_ideal {R : Type u} [CommRing R]
    [IsReduced R] [Finite (Ideal R)] :
    Nonempty (R ≃+* ∀ M : {M : Ideal R // M.IsMaximal}, R ⧸ M.1) := by
  have : IsArtinianRing R := by
    rw [isArtinianRing_iff]
    exact ⟨(Finite.wellFounded_of_trans_of_irrefl (r := (· < · : Submodule R R → _ → Prop))).apply⟩
  have : Fintype {M : Ideal R // M.IsMaximal} := Fintype.ofFinite _
  have hinf : (⨅ M : {M : Ideal R // M.IsMaximal}, M.1) = ⊥ := by
    have hset : Set.range (fun M : {M : Ideal R // M.IsMaximal} ↦ M.1) =
        {P : Ideal R | P.IsPrime} := by
      ext P
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨M, rfl⟩
        exact M.2.isPrime
      · intro hP
        have : P.IsPrime := hP
        exact ⟨⟨P, IsArtinianRing.isMaximal_of_isPrime P⟩, rfl⟩
    rw [iInf, hset, ← nilradical_eq_sInf, nilradical_eq_zero, Ideal.zero_eq_bot]
  have hcop : Pairwise (Function.onFun IsCoprime (fun M : {M : Ideal R // M.IsMaximal} ↦ M.1)) := by
    intro M₁ M₂ hne
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (M₁.2.coprime_of_ne M₂.2 (fun h ↦ hne (Subtype.ext h)))
  let e₁ : R ≃+* R ⧸ (⊥ : Ideal R) := (RingEquiv.quotientBot R).symm
  let e₂ : R ⧸ (⊥ : Ideal R) ≃+* R ⧸ (⨅ M : {M : Ideal R // M.IsMaximal}, M.1) :=
    Ideal.quotEquivOfEq hinf.symm
  let e₃ : R ⧸ (⨅ M : {M : Ideal R // M.IsMaximal}, M.1) ≃+*
      ∀ M : {M : Ideal R // M.IsMaximal}, R ⧸ M.1 :=
    Ideal.quotientInfRingEquivPiQuotient (fun M : {M : Ideal R // M.IsMaximal} ↦ M.1) hcop
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-! ### Prime ideal sum graph of a finite direct product of fields -/

/-- The ideal of `∀ i : Fin n, F i` whose `i`-th coordinate is `⊤` if `p i = true` and `⊥` if
`p i = false`. -/
def piFieldIdeal {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)] (p : Fin n → Bool) :
    Ideal (∀ i, F i) :=
  (piIdealEquiv F).symm (fun i ↦ if p i then ⊤ else ⊥)

/-- Definitional expansion of `piFieldIdeal`. -/
theorem piFieldIdeal_def {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)] (p : Fin n → Bool) :
    piFieldIdeal F p = (piIdealEquiv F).symm (fun i ↦ if p i then ⊤ else ⊥) := by
  rfl

/-- Coordinate projection of `piFieldIdeal`. -/
@[simp] theorem piIdealEquiv_piFieldIdeal {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    (p : Fin n → Bool) (i : Fin n) :
    piIdealEquiv F (piFieldIdeal F p) i = if p i then ⊤ else ⊥ := by
  rw [piFieldIdeal_def]
  exact congrFun ((piIdealEquiv F).apply_symm_apply _) i

/-- A `piFieldIdeal F p` as a vertex of `PIS(∀ i, F i)` whenever `p` takes both `true` and
`false`. -/
def piFieldVertex {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    (p : Fin n → Bool) (ht : ∃ i, p i = true) (hf : ∃ j, p j = false) :
    NonTrivialIdeal (∀ i, F i) :=
  ⟨piFieldIdeal F p,
    fun hbot ↦ by
      rcases ht with ⟨i, hi⟩
      have h := congrArg (fun I ↦ piIdealEquiv F I i) hbot
      simp [hi] at h,
    fun htop ↦ by
      rcases hf with ⟨j, hj⟩
      have h := congrArg (fun I ↦ piIdealEquiv F I j) htop
      simp [hj] at h⟩

/-- Definitional expansion of the underlying ideal of `piFieldVertex`. -/
theorem piFieldVertex_val_def {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    (p : Fin n → Bool) (ht : ∃ i, p i = true) (hf : ∃ j, p j = false) :
    (piFieldVertex F p ht hf).1 = piFieldIdeal F p := by
  rfl

/-- Coordinate projection of `piFieldVertex`. -/
@[simp] theorem piIdealEquiv_piFieldVertex {n : ℕ} (F : Fin n → Type*) [∀ i, Field (F i)]
    (p : Fin n → Bool) (ht : ∃ i, p i = true) (hf : ∃ j, p j = false) (i : Fin n) :
    piIdealEquiv F (piFieldVertex F p ht hf).1 i = if p i then ⊤ else ⊥ := by
  rw [piFieldVertex_val_def, piIdealEquiv_piFieldIdeal]

/-- The `k`-th maximal ideal `(F₀ × ⋯ × (0) × ⋯ × Fₙ₋₁)` as a vertex of `PIS(∀ i, F i)`
for `2 ≤ n`. -/
def piFieldMaxVertex {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)]
    (k : Fin n) : NonTrivialIdeal (∀ i, F i) :=
  piFieldVertex F (fun j ↦ decide (j ≠ k))
    (by
      have hex : ∃ j : Fin n, j ≠ k := by
        by_contra hall
        push Not at hall
        have hle : Fintype.card (Fin n) ≤ 1 :=
          Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
        simp at hle
        omega
      rcases hex with ⟨j, hj⟩
      exact ⟨j, by simp [hj]⟩)
    ⟨k, by simp⟩

/-- Definitional expansion of the underlying ideal of `piFieldMaxVertex`. -/
theorem piFieldMaxVertex_val_def {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)]
    (k : Fin n) :
    (piFieldMaxVertex hn F k).1 = piFieldIdeal F (fun j ↦ decide (j ≠ k)) := by
  rfl

/-- Coordinate projection of `piFieldMaxVertex`. -/
@[simp] theorem piIdealEquiv_piFieldMaxVertex {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*)
    [∀ i, Field (F i)] (k j : Fin n) :
    piIdealEquiv F (piFieldMaxVertex hn F k).1 j = if j = k then ⊥ else ⊤ := by
  rw [piFieldMaxVertex_val_def, piIdealEquiv_piFieldIdeal]
  by_cases h : j = k <;> simp [h]

/-- A vertex `v ≠ piFieldMaxVertex hn F k` is adjacent to `piFieldMaxVertex hn F k` iff its
`k`-th coordinate is `⊥`. -/
private lemma adj_piFieldMaxVertex_iff {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Type*)
    [∀ i, Field (F i)] (k : Fin n) {v : NonTrivialIdeal (∀ i, F i)}
    (hne : v ≠ piFieldMaxVertex hn F k) :
    (primeIdealSumGraph (∀ i, F i)).Adj (piFieldMaxVertex hn F k) v ↔
      piIdealEquiv F v.1 k = ⊥ := by
  rw [pi_fields_adj_iff]
  constructor
  · rintro ⟨_, m, hmk, hvm, _⟩
    rw [piIdealEquiv_piFieldMaxVertex] at hmk
    by_cases h : m = k
    · subst h; exact hvm
    · simp [h] at hmk
  · intro hvk
    refine ⟨hne.symm, k, by simp, hvk, fun j hj ↦ Or.inl (by simp [hj])⟩

/-- In a direct product of `n ≥ 3` fields, every pair of vertices of `PIS` has extended
distance at most `2`. -/
theorem edist_le_two_pi_fields {n : ℕ} (hn : 3 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)]
    (u v : NonTrivialIdeal (∀ i, F i)) :
    (primeIdealSumGraph (∀ i, F i)).edist u v ≤ 2 := by
  by_cases huv : u = v
  · rw [huv, SimpleGraph.edist_self]; exact bot_le
  have hn2 : 2 ≤ n := by omega
  by_cases hshare : ∃ k : Fin n, piIdealEquiv F u.1 k = ⊥ ∧ piIdealEquiv F v.1 k = ⊥
  · rcases hshare with ⟨k, huk, hvk⟩
    let mk := piFieldMaxVertex hn2 F k
    by_cases hum : u = mk
    · have hvne : v ≠ mk := fun h ↦ huv (hum.trans h.symm)
      have hadj : (primeIdealSumGraph (∀ i, F i)).Adj u v := by
        rw [hum]
        exact (adj_piFieldMaxVertex_iff hn2 F k hvne).mpr hvk
      rw [(edist_eq_one_iff_adj _).mpr hadj]
      norm_num
    · by_cases hvm : v = mk
      · have hune : u ≠ mk := fun h ↦ huv (h.trans hvm.symm)
        have hadj : (primeIdealSumGraph (∀ i, F i)).Adj u v := by
          rw [hvm]
          exact ((adj_piFieldMaxVertex_iff hn2 F k hune).mpr huk).symm
        rw [(edist_eq_one_iff_adj _).mpr hadj]
        norm_num
      · exact edist_le_two_of_exists_adj (primeIdealSumGraph (∀ i, F i))
          ((adj_piFieldMaxVertex_iff hn2 F k hum).mpr huk).symm
          ((adj_piFieldMaxVertex_iff hn2 F k hvm).mpr hvk)
  · push Not at hshare
    have hu_ex : ∃ i : Fin n, piIdealEquiv F u.1 i = ⊥ := by
      by_contra hall
      push Not at hall
      apply u.2.2
      apply (piIdealEquiv F).injective
      funext i
      rw [map_top (piIdealEquiv F), Pi.top_apply]
      rcases Ideal.eq_bot_or_top (piIdealEquiv F u.1 i) with hbot | htop
      · exact (hall i hbot).elim
      · exact htop
    have hv_ex : ∃ j : Fin n, piIdealEquiv F v.1 j = ⊥ := by
      by_contra hall
      push Not at hall
      apply v.2.2
      apply (piIdealEquiv F).injective
      funext j
      rw [map_top (piIdealEquiv F), Pi.top_apply]
      rcases Ideal.eq_bot_or_top (piIdealEquiv F v.1 j) with hbot | htop
      · exact (hall j hbot).elim
      · exact htop
    rcases hu_ex with ⟨i, hui⟩
    rcases hv_ex with ⟨j, hvj⟩
    have hvi : piIdealEquiv F v.1 i = ⊤ :=
      (Ideal.eq_bot_or_top _).resolve_left (hshare i hui)
    have huj : piIdealEquiv F u.1 j = ⊤ := by
      rcases Ideal.eq_bot_or_top (piIdealEquiv F u.1 j) with hbot | htop
      · exact (hshare j hbot hvj).elim
      · exact htop
    have hl_ex : ∃ l : Fin n, l ≠ i ∧ l ≠ j := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := by
        intro x _
        by_cases hxi : x = i
        · simp [hxi]
        · simp [hall x hxi]
      have hcard := Finset.card_le_card hsub
      have hle2 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      simp at hcard
      omega
    rcases hl_ex with ⟨l, hli, hlj⟩
    let w : NonTrivialIdeal (∀ m, F m) :=
      piFieldVertex F (fun m ↦ decide (m ≠ i ∧ m ≠ j))
        ⟨l, by simp [hli, hlj]⟩
        ⟨i, by simp⟩
    have hw_coord : ∀ m, piIdealEquiv F w.1 m = if m ≠ i ∧ m ≠ j then ⊤ else ⊥ := fun m ↦ by
      rw [piIdealEquiv_piFieldVertex]
      by_cases h : m ≠ i ∧ m ≠ j <;> simp [h]
    have huw_ne : u ≠ w := by
      intro heq
      have h := congrArg (fun I : NonTrivialIdeal (∀ m, F m) ↦ piIdealEquiv F I.1 j) heq
      rw [huj, hw_coord j] at h
      simp at h
    have hwv_ne : w ≠ v := by
      intro heq
      have h := congrArg (fun I : NonTrivialIdeal (∀ m, F m) ↦ piIdealEquiv F I.1 i) heq
      rw [hvi, hw_coord i] at h
      simp at h
    have hadj₁ : (primeIdealSumGraph (∀ m, F m)).Adj u w := by
      rw [pi_fields_adj_iff]
      refine ⟨huw_ne, i, hui, by rw [hw_coord i]; simp, fun m hmi ↦ ?_⟩
      by_cases hmj : m = j
      · subst hmj; exact Or.inl huj
      · exact Or.inr (by rw [hw_coord m]; simp [hmi, hmj])
    have hadj₂ : (primeIdealSumGraph (∀ m, F m)).Adj w v := by
      rw [pi_fields_adj_iff]
      refine ⟨hwv_ne, j, by rw [hw_coord j]; simp, hvj, fun m hmj ↦ ?_⟩
      by_cases hmi : m = i
      · subst hmi; exact Or.inr hvi
      · exact Or.inl (by rw [hw_coord m]; simp [hmi, hmj])
    exact edist_le_two_of_exists_adj (primeIdealSumGraph (∀ m, F m)) hadj₁ hadj₂

/-- For `n ≥ 3`, the distance from `piFieldMaxVertex` to any other vertex `v` is `1` if the
`k`-th coordinate of `v` is `⊥` and `2` if it is `⊤`. -/
private lemma edist_piFieldMaxVertex_eq_one_iff {n : ℕ} (hn : 3 ≤ n) (F : Fin n → Type*)
    [∀ i, Field (F i)] (k : Fin n) {v : NonTrivialIdeal (∀ i, F i)}
    (hne : v ≠ piFieldMaxVertex (by omega) F k) :
    (primeIdealSumGraph (∀ i, F i)).edist (piFieldMaxVertex (by omega) F k) v = 1 ↔
      piIdealEquiv F v.1 k = ⊥ := by
  rw [edist_eq_one_iff_adj, adj_piFieldMaxVertex_iff (by omega) F k hne]

private lemma edist_piFieldMaxVertex_eq_two_iff {n : ℕ} (hn : 3 ≤ n) (F : Fin n → Type*)
    [∀ i, Field (F i)] (k : Fin n) {v : NonTrivialIdeal (∀ i, F i)}
    (hne : v ≠ piFieldMaxVertex (by omega) F k) :
    (primeIdealSumGraph (∀ i, F i)).edist (piFieldMaxVertex (by omega) F k) v = 2 ↔
      piIdealEquiv F v.1 k = ⊤ := by
  constructor
  · intro h2
    rcases Ideal.eq_bot_or_top (piIdealEquiv F v.1 k) with hbot | htop
    · have h1 := (edist_piFieldMaxVertex_eq_one_iff hn F k hne).mpr hbot
      rw [h1] at h2
      norm_num at h2
    · exact htop
  · intro htop
    have hnadj : ¬(primeIdealSumGraph (∀ i, F i)).Adj (piFieldMaxVertex (by omega) F k) v := by
      rw [adj_piFieldMaxVertex_iff (by omega) F k hne, htop]
      exact top_ne_bot
    exact edist_eq_two_of_not_adj (primeIdealSumGraph (∀ i, F i)) hne.symm hnadj
      (edist_le_two_pi_fields hn F _ _)

/-- The number of non-trivial ideals of a direct product of `n ≥ 1` fields is `2 ^ n - 2`. -/
theorem card_nonTrivialIdeal_pi_fields {n : ℕ} (hn : 1 ≤ n) (F : Fin n → Type*)
    [∀ i, Field (F i)] :
    Nat.card (NonTrivialIdeal (∀ i, F i)) = 2 ^ n - 2 := by
  classical
  let eBool : ∀ i : Fin n, Ideal (F i) ≃ Bool := fun i ↦
    { toFun := fun I ↦ decide (I = ⊤)
      invFun := fun b ↦ if b then ⊤ else ⊥
      left_inv := fun I ↦ by
        rcases Ideal.eq_bot_or_top I with rfl | rfl <;> simp
      right_inv := fun b ↦ by cases b <;> simp }
  let eIdeal : Ideal (∀ i, F i) ≃ (Fin n → Bool) :=
    (piIdealEquiv F).toEquiv.trans (Equiv.piCongrRight eBool)
  have heBot : eIdeal ⊥ = fun _ ↦ false := by
    funext i
    simp [eIdeal, eBool]
  have heTop : eIdeal ⊤ = fun _ ↦ true := by
    funext i
    simp [eIdeal, eBool]
  let eNT : NonTrivialIdeal (∀ i, F i) ≃
      {f : Fin n → Bool // f ≠ (fun _ ↦ false) ∧ f ≠ (fun _ ↦ true)} :=
    { toFun := fun I ↦
        ⟨eIdeal I.1,
          fun h ↦ I.2.1 (eIdeal.injective (h.trans heBot.symm)),
          fun h ↦ I.2.2 (eIdeal.injective (h.trans heTop.symm))⟩
      invFun := fun f ↦
        ⟨eIdeal.symm f.1,
          fun h ↦ f.2.1 (by
            have h1 := congrArg eIdeal h
            rwa [eIdeal.apply_symm_apply, heBot] at h1),
          fun h ↦ f.2.2 (by
            have h1 := congrArg eIdeal h
            rwa [eIdeal.apply_symm_apply, heTop] at h1)⟩
      left_inv := fun I ↦ Subtype.ext (eIdeal.symm_apply_apply I.1)
      right_inv := fun f ↦ Subtype.ext (eIdeal.apply_symm_apply f.1) }
  rw [Nat.card_congr eNT, Nat.card_eq_fintype_card]
  have hne : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp at h0
  have hfilter :
      (Finset.univ.filter fun f : Fin n → Bool ↦
          f ≠ (fun _ ↦ false) ∧ f ≠ (fun _ ↦ true)) =
        Finset.univ \ {(fun _ : Fin n ↦ false), (fun _ : Fin n ↦ true)} := by
    ext f
    simp
  rw [Fintype.card_subtype, hfilter, Finset.card_sdiff]
  simp [Finset.card_pair hne]

/-! ### Figure 1 and `n = 3` case -/

/-- **Figure 1** (`main.tex:201-228`): For `R = F₁ × F₂ × F₃` with metric basis
`W = {m₀, m₁} = {(0) × F₂ × F₃, F₁ × (0) × F₃}`, the four remaining vertices have exact
distance pairs `(1, 2)`, `(2, 1)`, `(1, 1)`, and `(2, 2)` relative to `W`. -/
theorem figure_1_edist_pairs (F : Fin 3 → Type*) [∀ i, Field (F i)] :
    let G := primeIdealSumGraph (∀ i : Fin 3, F i)
    let m₀ := piFieldMaxVertex (by decide : 2 ≤ 3) F 0
    let m₁ := piFieldMaxVertex (by decide : 2 ≤ 3) F 1
    let m₂ := piFieldMaxVertex (by decide : 2 ≤ 3) F 2
    let v010 : NonTrivialIdeal (∀ i : Fin 3, F i) :=
      piFieldVertex F ![false, true, false] ⟨1, rfl⟩ ⟨0, rfl⟩
    let v100 : NonTrivialIdeal (∀ i : Fin 3, F i) :=
      piFieldVertex F ![true, false, false] ⟨0, rfl⟩ ⟨1, rfl⟩
    let v001 : NonTrivialIdeal (∀ i : Fin 3, F i) :=
      piFieldVertex F ![false, false, true] ⟨2, rfl⟩ ⟨0, rfl⟩
    (G.edist m₀ v010 = 1 ∧ G.edist m₁ v010 = 2) ∧
    (G.edist m₀ v100 = 2 ∧ G.edist m₁ v100 = 1) ∧
    (G.edist m₀ v001 = 1 ∧ G.edist m₁ v001 = 1) ∧
    (G.edist m₀ m₂ = 2 ∧ G.edist m₁ m₂ = 2) := by
  intro G m₀ m₁ m₂ v010 v100 v001
  have hne_010_0 : v010 ≠ m₀ := fun h ↦ by
    have := congrArg (fun I : NonTrivialIdeal (∀ i : Fin 3, F i) ↦ piIdealEquiv F I.1 2) h
    simp [v010, m₀] at this
  have hne_010_1 : v010 ≠ m₁ := fun h ↦ by
    have := congrArg (fun I : NonTrivialIdeal (∀ i : Fin 3, F i) ↦ piIdealEquiv F I.1 0) h
    simp [v010, m₁] at this
  have hne_100_0 : v100 ≠ m₀ := fun h ↦ by
    have := congrArg (fun I : NonTrivialIdeal (∀ i : Fin 3, F i) ↦ piIdealEquiv F I.1 0) h
    simp [v100, m₀] at this
  have hne_100_1 : v100 ≠ m₁ := fun h ↦ by
    have := congrArg (fun I : NonTrivialIdeal (∀ i : Fin 3, F i) ↦ piIdealEquiv F I.1 2) h
    simp [v100, m₁] at this
  have hne_001_0 : v001 ≠ m₀ := fun h ↦ by
    have := congrArg (fun I : NonTrivialIdeal (∀ i : Fin 3, F i) ↦ piIdealEquiv F I.1 1) h
    simp [v001, m₀] at this
  have hne_001_1 : v001 ≠ m₁ := fun h ↦ by
    have := congrArg (fun I : NonTrivialIdeal (∀ i : Fin 3, F i) ↦ piIdealEquiv F I.1 0) h
    simp [v001, m₁] at this
  have hne_2_0 : m₂ ≠ m₀ := fun h ↦ by
    have := congrArg (fun I : NonTrivialIdeal (∀ i : Fin 3, F i) ↦ piIdealEquiv F I.1 0) h
    simp [m₂, m₀] at this
  have hne_2_1 : m₂ ≠ m₁ := fun h ↦ by
    have := congrArg (fun I : NonTrivialIdeal (∀ i : Fin 3, F i) ↦ piIdealEquiv F I.1 1) h
    simp [m₂, m₁] at this
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (edist_piFieldMaxVertex_eq_one_iff (by decide) F 0 hne_010_0).mpr (by simp [v010])
  · exact (edist_piFieldMaxVertex_eq_two_iff (by decide) F 1 hne_010_1).mpr (by simp [v010])
  · exact (edist_piFieldMaxVertex_eq_two_iff (by decide) F 0 hne_100_0).mpr (by simp [v100])
  · exact (edist_piFieldMaxVertex_eq_one_iff (by decide) F 1 hne_100_1).mpr (by simp [v100])
  · exact (edist_piFieldMaxVertex_eq_one_iff (by decide) F 0 hne_001_0).mpr (by simp [v001])
  · exact (edist_piFieldMaxVertex_eq_one_iff (by decide) F 1 hne_001_1).mpr (by simp [v001])
  · exact (edist_piFieldMaxVertex_eq_two_iff (by decide) F 0 hne_2_0).mpr (by simp [m₂])
  · exact (edist_piFieldMaxVertex_eq_two_iff (by decide) F 1 hne_2_1).mpr (by simp [m₂])

/-- The prime ideal sum graph of a direct product of three fields has metric dimension `2`. -/
theorem metricDim_pi_fields_three (F : Fin 3 → Type*) [∀ i, Field (F i)] :
    (primeIdealSumGraph (∀ i : Fin 3, F i)).metricDim = 2 := by
  classical
  let G := primeIdealSumGraph (∀ i : Fin 3, F i)
  let m₀ := piFieldMaxVertex (by decide : 2 ≤ 3) F 0
  let m₁ := piFieldMaxVertex (by decide : 2 ≤ 3) F 1
  have hle : G.metricDim ≤ 2 := by
    let W : Finset (NonTrivialIdeal (∀ i : Fin 3, F i)) := {m₀, m₁}
    have hWgen : G.IsMetricGenerator (W : Set _) := by
      rw [G.isMetricGenerator_iff]
      intro u v huv
      by_cases hu0 : u = m₀
      · have h0 : G.edist m₀ v = 0 := by
          rw [← huv m₀ (by simp [W]), hu0, SimpleGraph.edist_self]
        exact hu0.trans (edist_eq_zero_iff.mp h0)
      by_cases hu1 : u = m₁
      · have h0 : G.edist m₁ v = 0 := by
          rw [← huv m₁ (by simp [W]), hu1, SimpleGraph.edist_self]
        exact hu1.trans (edist_eq_zero_iff.mp h0)
      by_cases hv0 : v = m₀
      · have h0 : G.edist m₀ u = 0 := by
          rw [huv m₀ (by simp [W]), hv0, SimpleGraph.edist_self]
        exact (edist_eq_zero_iff.mp h0).symm.trans hv0.symm
      by_cases hv1 : v = m₁
      · have h0 : G.edist m₁ u = 0 := by
          rw [huv m₁ (by simp [W]), hv1, SimpleGraph.edist_self]
        exact (edist_eq_zero_iff.mp h0).symm.trans hv1.symm
      have h0 : piIdealEquiv F u.1 0 = piIdealEquiv F v.1 0 := by
        have hdist : G.edist m₀ u = G.edist m₀ v := huv m₀ (by simp [W])
        rcases Ideal.eq_bot_or_top (piIdealEquiv F u.1 0) with hu | hu <;>
        rcases Ideal.eq_bot_or_top (piIdealEquiv F v.1 0) with hv | hv
        · exact hu.trans hv.symm
        · exfalso
          have h1 := (edist_piFieldMaxVertex_eq_one_iff (by decide) F 0 hu0).mpr hu
          have h2 := (edist_piFieldMaxVertex_eq_two_iff (by decide) F 0 hv0).mpr hv
          rw [h1, h2] at hdist
          norm_num at hdist
        · exfalso
          have h2 := (edist_piFieldMaxVertex_eq_two_iff (by decide) F 0 hu0).mpr hu
          have h1 := (edist_piFieldMaxVertex_eq_one_iff (by decide) F 0 hv0).mpr hv
          rw [h1, h2] at hdist
          norm_num at hdist
        · exact hu.trans hv.symm
      have h1 : piIdealEquiv F u.1 1 = piIdealEquiv F v.1 1 := by
        have hdist : G.edist m₁ u = G.edist m₁ v := huv m₁ (by simp [W])
        rcases Ideal.eq_bot_or_top (piIdealEquiv F u.1 1) with hu | hu <;>
        rcases Ideal.eq_bot_or_top (piIdealEquiv F v.1 1) with hv | hv
        · exact hu.trans hv.symm
        · exfalso
          have ha := (edist_piFieldMaxVertex_eq_one_iff (by decide) F 1 hu1).mpr hu
          have hb := (edist_piFieldMaxVertex_eq_two_iff (by decide) F 1 hv1).mpr hv
          rw [ha, hb] at hdist
          norm_num at hdist
        · exfalso
          have ha := (edist_piFieldMaxVertex_eq_two_iff (by decide) F 1 hu1).mpr hu
          have hb := (edist_piFieldMaxVertex_eq_one_iff (by decide) F 1 hv1).mpr hv
          rw [ha, hb] at hdist
          norm_num at hdist
        · exact hu.trans hv.symm
      have h2_det : ∀ x : NonTrivialIdeal (∀ i : Fin 3, F i), x ≠ m₀ → x ≠ m₁ →
          (piIdealEquiv F x.1 2 = ⊤ ↔
            piIdealEquiv F x.1 0 = ⊥ ∧ piIdealEquiv F x.1 1 = ⊥) := by
        intro x hx0 hx1
        constructor
        · intro hx2
          rcases Ideal.eq_bot_or_top (piIdealEquiv F x.1 0) with h0x | h0x <;>
          rcases Ideal.eq_bot_or_top (piIdealEquiv F x.1 1) with h1x | h1x
          · exact ⟨h0x, h1x⟩
          · exfalso
            apply hx0
            apply Subtype.ext
            apply (piIdealEquiv F).injective
            funext i
            fin_cases i
            · simp [m₀, h0x]
            · simp [m₀, h1x]
            · simp [m₀, hx2]
          · exfalso
            apply hx1
            apply Subtype.ext
            apply (piIdealEquiv F).injective
            funext i
            fin_cases i
            · simp [m₁, h0x]
            · simp [m₁, h1x]
            · simp [m₁, hx2]
          · exfalso
            apply x.2.2
            apply (piIdealEquiv F).injective
            funext i
            rw [map_top (piIdealEquiv F), Pi.top_apply]
            fin_cases i <;> simp [h0x, h1x, hx2]
        · rintro ⟨h0x, h1x⟩
          rcases Ideal.eq_bot_or_top (piIdealEquiv F x.1 2) with h2x | h2x
          · exfalso
            apply x.2.1
            apply (piIdealEquiv F).injective
            funext i
            rw [map_bot, Pi.bot_apply]
            fin_cases i <;> simp [h0x, h1x, h2x]
          · exact h2x
      have h2 : piIdealEquiv F u.1 2 = piIdealEquiv F v.1 2 := by
        rcases Ideal.eq_bot_or_top (piIdealEquiv F u.1 2) with hu2 | hu2 <;>
        rcases Ideal.eq_bot_or_top (piIdealEquiv F v.1 2) with hv2 | hv2
        · exact hu2.trans hv2.symm
        · exfalso
          have hpair := (h2_det v hv0 hv1).mp hv2
          rw [← h0, ← h1] at hpair
          exact bot_ne_top (hu2.symm.trans ((h2_det u hu0 hu1).mpr hpair))
        · exfalso
          have hpair := (h2_det u hu0 hu1).mp hu2
          rw [h0, h1] at hpair
          exact bot_ne_top (hv2.symm.trans ((h2_det v hv0 hv1).mpr hpair))
        · exact hu2.trans hv2.symm
      apply Subtype.ext
      apply (piIdealEquiv F).injective
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    exact (G.metricDim_le_of_isMetricGenerator hWgen).trans Finset.card_le_two
  have hge : 2 ≤ G.metricDim := by
    have : ∀ i : Fin 3, Finite (Ideal (F i)) := fun i ↦ finite_ideal_of_field (F i)
    have : Finite (Ideal (∀ i : Fin 3, F i)) :=
      Finite.of_equiv (∀ i : Fin 3, Ideal (F i)) (piIdealEquiv F).symm.toEquiv
    have := Fintype.ofFinite (NonTrivialIdeal (∀ i : Fin 3, F i))
    obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_metricDim
    have hbound := card_sdiff_le_pow_of_isMetricGenerator (U := Finset.univ) hS
      (Finset.Subset.refl S) (by simp) (d := 2)
      (fun w _ x _ ↦ edist_le_two_pi_fields (by decide) F w x)
    have hcard : Fintype.card (NonTrivialIdeal (∀ i : Fin 3, F i)) = 6 := by
      have h := card_nonTrivialIdeal_pi_fields (by decide : 1 ≤ 3) F
      rw [Nat.card_eq_fintype_card] at h
      omega
    have hdiff : (Finset.univ \ S).card = 6 - S.card := by
      rw [Finset.card_sdiff]
      simp [hcard]
    rw [hdiff] at hbound
    rw [← hScard]
    by_contra hlt
    have hS1 : S.card ≤ 1 := by omega
    have hpow : 2 ^ S.card ≤ 2 := by
      interval_cases S.card <;> decide
    omega
  exact le_antisymm hle hge

/-! ### Claims 1 and 2 for `n ≥ 4` fields -/

private lemma add_two_lt_two_pow {k : ℕ} (hk : 3 ≤ k) : k + 2 < 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : 3 ≤ m
    · have ihm := ih hm
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    · have hm2 : m = 2 := by omega
      subst hm2
      decide

/-- **Claim 1** (Proof of Theorem 2.1(2)): For `n ≥ 4` fields `F₁, …, Fₙ`,
`dim_M(PIS(F₁ × ⋯ × Fₙ)) ≥ n`. -/
theorem theorem_2_1_claim_1 {n : ℕ} (hn : 4 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)] :
    n ≤ (primeIdealSumGraph (∀ i, F i)).metricDim := by
  classical
  let G := primeIdealSumGraph (∀ i, F i)
  have : ∀ i : Fin n, Finite (Ideal (F i)) := fun i ↦ finite_ideal_of_field (F i)
  have : Finite (Ideal (∀ i, F i)) :=
    Finite.of_equiv (∀ i, Ideal (F i)) (piIdealEquiv F).symm.toEquiv
  have := Fintype.ofFinite (NonTrivialIdeal (∀ i, F i))
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_metricDim
  have hbound := card_sdiff_le_pow_of_isMetricGenerator (U := Finset.univ) hS
    (Finset.Subset.refl S) (by simp) (d := 2)
    (fun w _ x _ ↦ edist_le_two_pi_fields (by omega) F w x)
  have hcard : Fintype.card (NonTrivialIdeal (∀ i, F i)) = 2 ^ n - 2 := by
    have h := card_nonTrivialIdeal_pi_fields (by omega : 1 ≤ n) F
    rwa [Nat.card_eq_fintype_card] at h
  have hdiff : (Finset.univ \ S).card = 2 ^ n - 2 - S.card := by
    rw [Finset.card_sdiff]
    simp [hcard]
  rw [hdiff] at hbound
  have hineq : 2 ^ n ≤ 2 ^ S.card + S.card + 2 := by omega
  rw [← hScard]
  by_contra hlt
  have hkn : S.card + 1 ≤ n := by omega
  have h2pow_n : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  by_cases hk3 : 3 ≤ S.card
  · have hlt_succ : 2 ^ S.card + S.card + 2 < 2 ^ (S.card + 1) := by
      have h1 := add_two_lt_two_pow hk3
      rw [pow_succ']
      omega
    have hle_n : 2 ^ (S.card + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hkn
    omega
  · have hS2 : S.card ≤ 2 := by omega
    have hsmall : 2 ^ S.card + S.card + 2 < 16 := by
      interval_cases S.card <;> decide
    omega

/-- **Claim 2** (Proof of Theorem 2.1(2)): For `n ≥ 3` fields `F₁, …, Fₙ`, the set of maximal
ideals `{m₁, …, mₙ}` is a resolving set of `PIS(F₁ × ⋯ × Fₙ)`, hence
`dim_M(PIS(F₁ × ⋯ × Fₙ)) ≤ n`. -/
theorem theorem_2_1_claim_2 {n : ℕ} (hn : 3 ≤ n) (F : Fin n → Type*) [∀ i, Field (F i)] :
    (primeIdealSumGraph (∀ i, F i)).metricDim ≤ n := by
  classical
  let G := primeIdealSumGraph (∀ i, F i)
  have hn2 : 2 ≤ n := by omega
  let W : Finset (NonTrivialIdeal (∀ i, F i)) :=
    Finset.univ.image (fun i : Fin n ↦ piFieldMaxVertex hn2 F i)
  have hWgen : G.IsMetricGenerator (W : Set _) := by
    rw [G.isMetricGenerator_iff]
    intro u v huv
    by_cases hu : ∃ i : Fin n, u = piFieldMaxVertex hn2 F i
    · rcases hu with ⟨i, rfl⟩
      have hmem : piFieldMaxVertex hn2 F i ∈ (W : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have h0 : G.edist (piFieldMaxVertex hn2 F i) v = 0 := by
        rw [← huv _ hmem, SimpleGraph.edist_self]
      exact edist_eq_zero_iff.mp h0
    by_cases hv : ∃ i : Fin n, v = piFieldMaxVertex hn2 F i
    · rcases hv with ⟨i, rfl⟩
      have hmem : piFieldMaxVertex hn2 F i ∈ (W : Set _) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have h0 : G.edist (piFieldMaxVertex hn2 F i) u = 0 := by
        rw [huv _ hmem, SimpleGraph.edist_self]
      exact (edist_eq_zero_iff.mp h0).symm
    push Not at hu hv
    apply Subtype.ext
    apply (piIdealEquiv F).injective
    funext i
    have hmem : piFieldMaxVertex hn2 F i ∈ (W : Set _) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hdist : G.edist (piFieldMaxVertex hn2 F i) u =
        G.edist (piFieldMaxVertex hn2 F i) v := huv _ hmem
    rcases Ideal.eq_bot_or_top (piIdealEquiv F u.1 i) with hui | hui <;>
    rcases Ideal.eq_bot_or_top (piIdealEquiv F v.1 i) with hvi | hvi
    · exact hui.trans hvi.symm
    · exfalso
      have h1 := (edist_piFieldMaxVertex_eq_one_iff hn F i (hu i)).mpr hui
      have h2 := (edist_piFieldMaxVertex_eq_two_iff hn F i (hv i)).mpr hvi
      rw [h1, h2] at hdist
      norm_num at hdist
    · exfalso
      have h2 := (edist_piFieldMaxVertex_eq_two_iff hn F i (hu i)).mpr hui
      have h1 := (edist_piFieldMaxVertex_eq_one_iff hn F i (hv i)).mpr hvi
      rw [h1, h2] at hdist
      norm_num at hdist
    · exact hui.trans hvi.symm
  calc G.metricDim ≤ W.card := G.metricDim_le_of_isMetricGenerator hWgen
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

/-! ### Theorem 2.1: Metric dimension for reduced rings -/

/-- **Theorem 2.1(1)** (`main.tex:178-185`): If `R` is a reduced commutative ring such that
`PIS(R)` has finite metric dimension and `|Max(R)| = 3`, then `dim_M(PIS(R)) = 2`. -/
theorem theorem_2_1_part1 {R : Type u} [CommRing R] [IsReduced R]
    (hfin : HasFiniteMetricDim (primeIdealSumGraph R))
    (hmax : Nat.card {M : Ideal R // M.IsMaximal} = 3) :
    (primeIdealSumGraph R).metricDim = 2 := by
  have : Finite (Ideal R) := lemma_2_1_hasFiniteMetricDim_iff_finite_ideal.mp hfin
  obtain ⟨e₁⟩ := ringEquiv_pi_quotient_maximal_of_isReduced_finite_ideal (R := R)
  have : Fintype {M : Ideal R // M.IsMaximal} := Fintype.ofFinite _
  have hcard : Fintype.card {M : Ideal R // M.IsMaximal} = 3 := by
    rwa [Nat.card_eq_fintype_card] at hmax
  let σ : {M : Ideal R // M.IsMaximal} ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  let e₂ : (∀ M : {M : Ideal R // M.IsMaximal}, R ⧸ M.1) ≃+*
      (∀ i : Fin 3, R ⧸ (σ.symm i).1) :=
    RingEquiv.piCongrLeft' (fun M : {M : Ideal R // M.IsMaximal} ↦ R ⧸ M.1) σ
  have : ∀ i : Fin 3, (σ.symm i).1.IsMaximal := fun i ↦ (σ.symm i).2
  let _ : ∀ i : Fin 3, Field (R ⧸ (σ.symm i).1) := fun i ↦ Ideal.Quotient.field (σ.symm i).1
  rw [metricDim_primeIdealSumGraph_congr (e₁.trans e₂)]
  exact metricDim_pi_fields_three (fun i : Fin 3 ↦ R ⧸ (σ.symm i).1)

/-- **Theorem 2.1(2)** (`main.tex:178-185`): If `R` is a reduced commutative ring such that
`PIS(R)` has finite metric dimension and `|Max(R)| = n ≥ 4`, then `dim_M(PIS(R)) = n`. -/
theorem theorem_2_1_part2 {R : Type u} [CommRing R] [IsReduced R]
    (hfin : HasFiniteMetricDim (primeIdealSumGraph R))
    (hmax : 4 ≤ Nat.card {M : Ideal R // M.IsMaximal}) :
    (primeIdealSumGraph R).metricDim = Nat.card {M : Ideal R // M.IsMaximal} := by
  have : Finite (Ideal R) := lemma_2_1_hasFiniteMetricDim_iff_finite_ideal.mp hfin
  obtain ⟨e₁⟩ := ringEquiv_pi_quotient_maximal_of_isReduced_finite_ideal (R := R)
  have : Fintype {M : Ideal R // M.IsMaximal} := Fintype.ofFinite _
  set n := Nat.card {M : Ideal R // M.IsMaximal} with hn_def
  have hcard : Fintype.card {M : Ideal R // M.IsMaximal} = n :=
    (Nat.card_eq_fintype_card).symm
  let σ : {M : Ideal R // M.IsMaximal} ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let e₂ : (∀ M : {M : Ideal R // M.IsMaximal}, R ⧸ M.1) ≃+*
      (∀ i : Fin n, R ⧸ (σ.symm i).1) :=
    RingEquiv.piCongrLeft' (fun M : {M : Ideal R // M.IsMaximal} ↦ R ⧸ M.1) σ
  have : ∀ i : Fin n, (σ.symm i).1.IsMaximal := fun i ↦ (σ.symm i).2
  let _ : ∀ i : Fin n, Field (R ⧸ (σ.symm i).1) := fun i ↦ Ideal.Quotient.field (σ.symm i).1
  rw [metricDim_primeIdealSumGraph_congr (e₁.trans e₂)]
  exact le_antisymm
    (theorem_2_1_claim_2 (by omega) (fun i : Fin n ↦ R ⧸ (σ.symm i).1))
    (theorem_2_1_claim_1 hmax (fun i : Fin n ↦ R ⧸ (σ.symm i).1))

end

end Papers.arxiv_2303_05931
