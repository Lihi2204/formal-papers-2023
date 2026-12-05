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

public import Papers.arxiv_2308_04910.Games
public import Papers.arxiv_2308_04910.Semirings
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness Counterexamples for `G` on `𝕋`, `𝔻`, `𝕍`, and `𝕃`

Section 4.2 (`lem-soundVG`, `thm-soundVG` on `TropSemiring`, `DoubtSemiring`, `ViterbiSemiring`,
and `LukasiewiczSemiring`, and the infinitary truncation `tropToDoubtInfHom`) of Brinke, Grädel,
and Mrkonjić (`arXiv:2308.04910v1`), proved under standard Lean axioms
(`BrinkeGraedelMrkonjic.tex` L1358–1432).

## Formalization Notes

* `BrinkeGraedelMrkonjic.tex` L1400 claims the chain `s_∞^1 + f(1) · s_1 ≤ s_∞^2 + f(2) · s_2 ≤ …`
  is strictly upper bounded by `0.5`, contradicting `s_∞^1 + f(1) · s_1 > 0.5` (`L1397`); we prove
  the counterexample `¬ (∀ m ≥ 1, soundVGVal m < 1 / 2)` and the sharp upper bound `< 1`.
-/

public section
namespace Papers.arxiv_2308_04910
open FirstOrder
open scoped ENNReal
universe u v w w' s

/-! ### Homomorphism and transport helpers -/

private lemma ennreal_finset_sum_min_one {α : Type*} (s : Finset α) (g : α → ℝ≥0∞) :
    min (∑ x ∈ s, g x) 1 = min (∑ x ∈ s, min (g x) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 (u v : ℝ≥0∞) : min (u + v) 1 = min (min u 1 + min v 1) 1 := by
      rcases le_total u 1 with hu | hu <;> rcases le_total v 1 with hv | hv
      · rw [min_eq_left hu, min_eq_left hv]
      · rw [min_eq_left hu, min_eq_right hv, min_eq_right (le_add_left hv),
          min_eq_right (le_add_left le_rfl)]
      · rw [min_eq_right hu, min_eq_left hv, min_eq_right (le_add_right hu),
          min_eq_right (le_add_right le_rfl)]
      · rw [min_eq_right hu, min_eq_right hv, min_eq_right (le_add_right hu),
          min_eq_right (le_add_right le_rfl)]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h1, ih]
    conv_rhs => rw [h1, min_eq_left (min_le_right (g a) 1)]

private lemma iSup_finset_sum_le_of_fiberMult_eq' {S : Type s} {ι₁ : Type w} {ι₂ : Type w'}
    {f₁ : ι₁ → S} {f₂ : ι₂ → S} (hμ : fiberMult f₁ = fiberMult f₂) (w : S → ℝ≥0∞) :
    (⨆ s₁ : Finset ι₁, ∑ i ∈ s₁, w (f₁ i)) ≤ ⨆ s₂ : Finset ι₂, ∑ j ∈ s₂, w (f₂ j) := by
  classical
  refine iSup_le fun s₁ ↦ ?_
  have hfib (a : S) : Nonempty ({x : s₁ // f₁ x.1 = a} ↪ {j : ι₂ // f₂ j = a}) := by
    by_cases hfin₂ : Finite {j : ι₂ // f₂ j = a}
    · have hcard := congrFun hμ a
      rw [fiberMult_def, fiberMult_def] at hcard
      have hfin₁ : Finite {i : ι₁ // f₁ i = a} := by
        rwa [← ENat.card_lt_top, hcard, ENat.card_lt_top]
      let _ := Fintype.ofFinite {i : ι₁ // f₁ i = a}
      let _ := Fintype.ofFinite {j : ι₂ // f₂ j = a}
      have hc1 : Fintype.card {x : s₁ // f₁ x.1 = a} ≤ Fintype.card {i : ι₁ // f₁ i = a} :=
        Fintype.card_le_of_injective (fun x ↦ (⟨x.1.1, x.2⟩ : {i : ι₁ // f₁ i = a}))
          fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      have hc2 : Fintype.card {i : ι₁ // f₁ i = a} = Fintype.card {j : ι₂ // f₂ j = a} := by
        simpa using hcard
      exact ⟨(Fintype.equivFin _).toEmbedding.trans
        ((Fin.castLEEmb (hc2 ▸ hc1)).trans (Fintype.equivFin _).symm.toEmbedding)⟩
    · have _ : Infinite {j : ι₂ // f₂ j = a} := not_finite_iff_infinite.mp hfin₂
      exact ⟨(Fintype.equivFin _).toEmbedding.trans
        ((⟨Fin.val, Fin.val_injective⟩ : Fin _ ↪ ℕ).trans (Infinite.natEmbedding _))⟩
  let gFib := fun a ↦ Classical.choice (hfib a)
  let emb : s₁ ↪ ι₂ := ⟨fun x ↦ (gFib (f₁ x.1) ⟨x, rfl⟩).1, fun x y hxy ↦ by
    have ha : f₁ x.1 = f₁ y.1 :=
      (gFib (f₁ x.1) ⟨x, rfl⟩).2.symm.trans ((congrArg f₂ hxy).trans (gFib (f₁ y.1) ⟨y, rfl⟩).2)
    have hp : ∀ {a₁ a₂ : S} (u₁ : {z : s₁ // f₁ z.1 = a₁}) (u₂ : {z : s₁ // f₁ z.1 = a₂}),
        a₁ = a₂ → (gFib a₁ u₁).1 = (gFib a₂ u₂).1 → u₁.1 = u₂.1 := fun u₁ u₂ h h' ↦ by
      subst h; exact congrArg Subtype.val ((gFib _).injective (Subtype.ext h'))
    exact hp ⟨x, rfl⟩ ⟨y, rfl⟩ ha hxy⟩
  have heq : ∑ j ∈ Finset.univ.map emb, w (f₂ j) = ∑ i ∈ s₁, w (f₁ i) :=
    (Finset.sum_map _ _ _).trans ((Finset.sum_congr rfl fun x _ ↦
      congrArg w (gFib (f₁ x.1) ⟨x, rfl⟩).2).trans (Finset.sum_coe_sort s₁ (fun i ↦ w (f₁ i))))
  exact heq ▸ le_iSup (fun s₂ : Finset ι₂ ↦ ∑ j ∈ s₂, w (f₂ j)) (Finset.univ.map emb)

private lemma iSup_finset_sum_of_fiberMult_eq' {S : Type s} {ι₁ : Type w} {ι₂ : Type w'}
    {f₁ : ι₁ → S} {f₂ : ι₂ → S} (hμ : fiberMult f₁ = fiberMult f₂) (w : S → ℝ≥0∞) :
    (⨆ s₁ : Finset ι₁, ∑ i ∈ s₁, w (f₁ i)) = ⨆ s₂ : Finset ι₂, ∑ j ∈ s₂, w (f₂ j) :=
  le_antisymm (iSup_finset_sum_le_of_fiberMult_eq' hμ w)
    (iSup_finset_sum_le_of_fiberMult_eq' hμ.symm w)

private lemma iInf_fiberMult' {S : Type s} {ι : Type w} (f : ι → S) (g : S → ℝ≥0∞) :
    (⨅ a : {x : S // fiberMult f x ≠ 0}, g a.1) = ⨅ i, g (f i) :=
  le_antisymm
    (le_iInf fun i ↦ iInf_le (fun a : {x : S // fiberMult f x ≠ 0} ↦ g a.1)
      ⟨f i, by
        rw [fiberMult_def, ne_eq, ENat.card_eq_zero_iff_empty, not_isEmpty_iff]
        exact ⟨⟨i, rfl⟩⟩⟩)
    (le_iInf fun ⟨_, hx⟩ ↦ by
      rw [fiberMult_def, ne_eq, ENat.card_eq_zero_iff_empty, not_isEmpty_iff] at hx
      obtain ⟨i, hi⟩ := hx; exact hi ▸ iInf_le (g ∘ f) i)

@[simp]
theorem tropToDoubtHom_val (x : TropSemiring) :
    (tropToDoubtHom x).val = (min x.cost (1 : ℝ≥0∞)).toReal := by
  have h_id (d : DoubtSemiring) : tropToDoubtHom ⟨ENNReal.ofReal d.val⟩ = d := by
    have h1 : isum (fun _ : Fin 1 ↦ d) = d := by simp
    have hinf : (⨅ a : {x : DoubtSemiring // fiberMult (fun _ : Fin 1 ↦ d) x ≠ 0},
        ENNReal.ofReal a.1.val) = ENNReal.ofReal d.val := by
      rw [iInf_fiberMult' (fun _ : Fin 1 ↦ d) (fun z ↦ ENNReal.ofReal z.val)]; exact ciInf_const
    rw [isum_def] at h1
    change tropToDoubtHom ⟨⨅ a : {x : DoubtSemiring // fiberMult (fun _ : Fin 1 ↦ d) x ≠ 0},
      ENNReal.ofReal a.1.val⟩ = d at h1
    rwa [hinf] at h1
  have h_one : tropToDoubtHom ⟨1⟩ = 0 := by simpa using h_id 0
  rcases le_total x.cost 1 with hx | hx
  · let d : DoubtSemiring := ⟨x.cost.toReal, ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hx)⟩
    have heq : (⟨ENNReal.ofReal d.val⟩ : TropSemiring) = x :=
      TropSemiring.ext (ENNReal.ofReal_toReal (hx.trans_lt ENNReal.one_lt_top).ne)
    have hd := congrArg DoubtSemiring.val (h_id d)
    rw [heq] at hd; rw [min_eq_left hx]; exact hd
  · have heq : x = ⟨1⟩ * ⟨x.cost - 1⟩ := TropSemiring.ext (add_tsub_cancel_of_le hx).symm
    conv_lhs => rw [heq, map_mul, h_one, zero_mul, DoubtSemiring.zero_val]
    rw [min_eq_right hx, ENNReal.toReal_one]

private lemma tropToDoubtHom_isum {ι : Type} (f : ι → TropSemiring) :
    tropToDoubtHom (isum f) = isum (⇑tropToDoubtHom ∘ f) := DoubtSemiring.ext <| by
  have hof (u : ℝ≥0∞) : ENNReal.ofReal (min u (1 : ℝ≥0∞)).toReal = min u 1 :=
    ENNReal.ofReal_toReal (min_le_right u 1 |>.trans_lt ENNReal.one_lt_top).ne
  simp only [isum_def]
  change (tropToDoubtHom (InfinitarySemiring.msum (fiberMult f))).val =
    (tropToDoubtHom ⟨⨅ a : {x : DoubtSemiring // fiberMult (⇑tropToDoubtHom ∘ f) x ≠ 0},
      ENNReal.ofReal a.1.val⟩).val
  rw [← isum_def, tropToDoubtHom_val, tropToDoubtHom_val, isum_tropSemiring_cost]
  dsimp only
  rw [iInf_fiberMult' (⇑tropToDoubtHom ∘ f) (fun z ↦ ENNReal.ofReal z.val)]
  simp only [Function.comp_apply, tropToDoubtHom_val, hof]
  exact congrArg ENNReal.toReal <| le_antisymm
    (le_min (le_iInf fun i ↦ min_le_min_right 1 (iInf_le _ i)) (min_le_right _ 1))
    (le_min (le_iInf fun i ↦ min_le_of_left_le ((iInf_le _ i).trans (min_le_left _ 1)))
      (min_le_right _ 1))

private lemma tropToDoubtHom_iprod {ι : Type} (f : ι → TropSemiring) :
    tropToDoubtHom (iprod f) = iprod (⇑tropToDoubtHom ∘ f) := DoubtSemiring.ext <| by
  classical
  have hof (u : ℝ≥0∞) : ENNReal.ofReal (min u (1 : ℝ≥0∞)).toReal = min u 1 :=
    ENNReal.ofReal_toReal (min_le_right u 1 |>.trans_lt ENNReal.one_lt_top).ne
  simp only [iprod_def]
  change (tropToDoubtHom (InfinitarySemiring.mprod (fiberMult f))).val =
    (tropToDoubtHom ⟨⨆ s : Finset (MultCarrier (fiberMult (⇑tropToDoubtHom ∘ f))),
      ∑ x ∈ s, ENNReal.ofReal x.1.val⟩).val
  rw [← iprod_def, tropToDoubtHom_val, tropToDoubtHom_val, iprod_tropSemiring_cost]
  dsimp only
  have hsup : (⨆ s : Finset (MultCarrier (fiberMult (⇑tropToDoubtHom ∘ f))),
      ∑ x ∈ s, ENNReal.ofReal x.1.val) =
      ⨆ s : Finset _, ∑ i ∈ s, ENNReal.ofReal (tropToDoubtHom (f i)).val :=
    iSup_finset_sum_of_fiberMult_eq' (fiberMult_multCarrier_fst _)
      (fun z : DoubtSemiring ↦ ENNReal.ofReal z.val)
  rw [hsup]
  simp only [tropToDoubtHom_val, hof]
  refine congrArg ENNReal.toReal <| le_antisymm ?_
    (min_le_min_right 1 <| iSup_mono fun s ↦ Finset.sum_le_sum fun i _ ↦ min_le_left _ 1)
  by_cases hall : ∀ s : Finset _, ∑ i ∈ s, (f i).cost ≤ 1
  · have hle1 : (⨆ s : Finset _, ∑ i ∈ s, (f i).cost) ≤ 1 := iSup_le hall
    rw [min_eq_left hle1]
    refine le_min (iSup_le fun s ↦ le_trans (le_of_eq ?_) (le_iSup (fun t : Finset _ ↦
        ∑ i ∈ t, min (f i).cost 1) s)) hle1
    exact Finset.sum_congr rfl fun i hi ↦ (min_eq_left ((Finset.single_le_sum (f := fun j ↦
      (f j).cost) (fun _ _ ↦ zero_le) hi).trans (hall s))).symm
  · push Not at hall; obtain ⟨s₀, hs₀⟩ := hall
    have h1 : (1 : ℝ≥0∞) ≤ ⨆ t : Finset _, ∑ i ∈ t, min (f i).cost 1 := by
      have hs := ennreal_finset_sum_min_one s₀ (fun i ↦ (f i).cost)
      rw [min_eq_right hs₀.le] at hs
      exact (hs ▸ min_le_left _ _).trans (le_iSup (fun t : Finset _ ↦
        ∑ i ∈ t, min (f i).cost 1) s₀)
    rw [min_eq_right h1]; exact min_le_right _ 1

/-- Infinitary truncation homomorphism `t ↦ min(t, 1)` from `TropSemiring` to `DoubtSemiring`. -/
noncomputable def tropToDoubtInfHom : InfinitaryHom TropSemiring DoubtSemiring :=
  InfinitaryHom.ofMap tropToDoubtHom tropToDoubtHom_isum tropToDoubtHom_iprod

@[simp]
theorem tropToDoubtInfHom_val (x : TropSemiring) :
    (tropToDoubtInfHom x).val = (min x.cost (1 : ℝ≥0∞)).toReal := by
  have h : tropToDoubtInfHom x = tropToDoubtHom x :=
    InfinitaryHom.ofMap_apply tropToDoubtHom tropToDoubtHom_isum tropToDoubtHom_iprod x
  rw [h, tropToDoubtHom_val]

private lemma isModelDefining_mapVal_of_eq_zero_iff {L : Language.{u, v}} {A : Type w}
    {S T : Type*} [Zero S] [Zero T] {π : Interp L A S} (hπ : π.IsModelDefining)
    (f : S → T) (hf0 : ∀ x : S, f x = 0 ↔ x = 0) : (π.mapVal f).IsModelDefining :=
  Interp.isModelDefining_iff.mpr fun l ↦ by
    simpa [Interp.mapVal_apply, hf0] using Interp.isModelDefining_iff.mp hπ l

private lemma localIso_mapVal {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {S T : Type*} {n : ℕ} {πA : Interp L A S} {a : Fin n → A} {πB : Interp L B S}
    {b : Fin n → B} (f : S → T) (h : Interp.LocalIso πA a πB b) :
    Interp.LocalIso (πA.mapVal f) a (πB.mapVal f) b :=
  let ⟨he, hl⟩ := Interp.localIso_iff.mp h
  Interp.localIso_iff.mpr ⟨he, fun l ↦ by simp only [Interp.mapVal_apply]; exact congrArg f (hl l)⟩

private lemma efWin_mapVal {L : Language.{u, v}} {A : Type w} {B : Type w'} {S T : Type*}
    (f : S → T) : ∀ {m k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S}
      {b : Fin k → B}, EFWin m πA a πB b → EFWin m (πA.mapVal f) a (πB.mapVal f) b
  | 0, _, _, _, _, _, h => (efWin_zero _ _ _ _).mpr (localIso_mapVal f ((efWin_zero _ _ _ _).mp h))
  | m + 1, _, _, _, _, _, h => by
      obtain ⟨hloc, hf, hb⟩ := (efWin_succ m _ _ _ _).mp h
      exact (efWin_succ m _ _ _ _).mpr ⟨localIso_mapVal f hloc,
        fun x ↦ let ⟨y, hy⟩ := hf x; ⟨y, efWin_mapVal f hy⟩,
        fun y ↦ let ⟨x, hx⟩ := hb y; ⟨x, efWin_mapVal f hx⟩⟩

private def equivToInfHom {S T : Type s} [InfinitarySemiring S] [InfinitarySemiring T]
    (e : InfinitaryEquiv S T) : InfinitaryHom S T :=
  InfinitaryHom.ofMap e.toRingEquiv.toRingHom e.map_isum' e.map_iprod'

private lemma equivToInfHom_apply {S T : Type s} [InfinitarySemiring S] [InfinitarySemiring T]
    (e : InfinitaryEquiv S T) (x : S) : equivToInfHom e x = e.toRingEquiv x :=
  InfinitaryHom.ofMap_apply e.toRingEquiv.toRingHom e.map_isum' e.map_iprod' x

private lemma equivSymmInfHom_isum {S T : Type s} [InfinitarySemiring S] [InfinitarySemiring T]
    (e : InfinitaryEquiv S T) {ι : Type s} (g : ι → T) :
    e.toRingEquiv.symm.toRingHom (isum g) = isum (⇑e.toRingEquiv.symm.toRingHom ∘ g) :=
  e.toRingEquiv.injective <| by
    have h := (equivToInfHom e).map_isum (fun i : ι ↦ e.toRingEquiv.symm (g i))
    have hfg : (⇑(equivToInfHom e) ∘ fun i ↦ e.toRingEquiv.symm (g i)) = g := by
      ext i; rw [Function.comp_apply, equivToInfHom_apply, e.toRingEquiv.apply_symm_apply]
    calc e.toRingEquiv (e.toRingEquiv.symm.toRingHom (isum g))
      _ = isum g := e.toRingEquiv.apply_symm_apply _
      _ = (equivToInfHom e) (isum fun i ↦ e.toRingEquiv.symm (g i)) := by rw [h, hfg]
      _ = e.toRingEquiv (isum (⇑e.toRingEquiv.symm.toRingHom ∘ g)) := equivToInfHom_apply _ _

private lemma equivSymmInfHom_iprod {S T : Type s} [InfinitarySemiring S] [InfinitarySemiring T]
    (e : InfinitaryEquiv S T) {ι : Type s} (g : ι → T) :
    e.toRingEquiv.symm.toRingHom (iprod g) = iprod (⇑e.toRingEquiv.symm.toRingHom ∘ g) :=
  e.toRingEquiv.injective <| by
    have h := (equivToInfHom e).map_iprod (fun i : ι ↦ e.toRingEquiv.symm (g i))
    have hfg : (⇑(equivToInfHom e) ∘ fun i ↦ e.toRingEquiv.symm (g i)) = g := by
      ext i; rw [Function.comp_apply, equivToInfHom_apply, e.toRingEquiv.apply_symm_apply]
    calc e.toRingEquiv (e.toRingEquiv.symm.toRingHom (iprod g))
      _ = iprod g := e.toRingEquiv.apply_symm_apply _
      _ = (equivToInfHom e) (iprod fun i ↦ e.toRingEquiv.symm (g i)) := by rw [h, hfg]
      _ = e.toRingEquiv (iprod (⇑e.toRingEquiv.symm.toRingHom ∘ g)) := equivToInfHom_apply _ _

private def equivSymmInfHom {S T : Type s} [InfinitarySemiring S] [InfinitarySemiring T]
    (e : InfinitaryEquiv S T) : InfinitaryHom T S :=
  InfinitaryHom.ofMap e.toRingEquiv.symm.toRingHom
    (equivSymmInfHom_isum e) (equivSymmInfHom_iprod e)

private lemma equivSymmInfHom_apply {S T : Type s} [InfinitarySemiring S] [InfinitarySemiring T]
    (e : InfinitaryEquiv S T) (y : T) : equivSymmInfHom e y = e.toRingEquiv.symm y :=
  InfinitaryHom.ofMap_apply e.toRingEquiv.symm.toRingHom
    (equivSymmInfHom_isum e) (equivSymmInfHom_iprod e) y

private lemma not_gSound_of_infinitaryEquiv {S T : Type s} [InfinitarySemiring S]
    [InfinitarySemiring T] (e : InfinitaryEquiv S T) (h : ¬ GSound T) : ¬ GSound S := by
  intro hs; apply h; intro L _ _ A B _ _ πA πB hA hB hw
  let es := equivSymmInfHom e; let ef := equivToInfHom e
  have hz (x : T) : es x = 0 ↔ x = 0 :=
    (equivSymmInfHom_apply e x).symm ▸
      map_eq_zero_iff e.toRingEquiv.symm e.toRingEquiv.symm.injective
  have heq := hs (πA.mapVal es) (πB.mapVal es) (isModelDefining_mapVal_of_eq_zero_iff hA _ hz)
    (isModelDefining_mapVal_of_eq_zero_iff hB _ hz)
    (efUnrestrictedWin_iff.mpr fun m ↦ efWin_mapVal es ((efUnrestrictedWin_iff.mp hw) m))
  dsimp only at heq; rw [Interp.elemEquiv_def] at heq ⊢; intro φ
  have hφ := congrArg ef (heq φ)
  rw [Interp.eval_comp, Interp.eval_comp] at hφ
  have hπ {C : Type s} (π : Interp L C T) : (π.mapVal es).mapVal ef = π :=
    DFunLike.ext _ _ fun l ↦ by
      rw [Interp.mapVal_apply, Interp.mapVal_apply, equivToInfHom_apply, equivSymmInfHom_apply,
        e.toRingEquiv.apply_symm_apply]
  rwa [hπ πA, hπ πB] at hφ

/-! ### Lemma `lem-soundVG`, Theorem `thm-soundVG`, and the L1400 Erratum -/

section SoundVG

/-- Edge-weight sequence `s_i = 1 / (i · 2^(i + 1))` for `i ≥ 1` (`0` at `i = 0`). -/
noncomputable def soundVGSeq (i : ℕ) : ℝ :=
  if i = 0 then 0 else 1 / ((i : ℝ) * 2 ^ (i + 1))

theorem soundVGSeq_zero : soundVGSeq 0 = 0 := by simp [soundVGSeq]
theorem soundVGSeq_succ (i : ℕ) :
    soundVGSeq (i + 1) = 1 / (((i + 1 : ℕ) : ℝ) * 2 ^ (i + 2)) := by simp [soundVGSeq]
theorem soundVGSeq_nonneg (i : ℕ) : 0 ≤ soundVGSeq i := by
  cases i with | zero => simp [soundVGSeq] | succ i => rw [soundVGSeq_succ]; positivity
theorem soundVGSeq_pos {i : ℕ} (hi : 1 ≤ i) : 0 < soundVGSeq i := by
  cases i with | zero => omega | succ k => rw [soundVGSeq_succ]; positivity
theorem soundVGSeq_le_one (i : ℕ) : soundVGSeq i ≤ 1 := by
  cases i with
  | zero => simp [soundVGSeq]
  | succ i =>
    rw [soundVGSeq_succ, div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast Nat.succ_pos i
    have h2 : (1 : ℝ) ≤ 2 ^ (i + 2) := by exact_mod_cast Nat.one_le_pow _ 2 (by omega)
    nlinarith

private lemma soundVGSeq_succ_le_geom (j : ℕ) :
    soundVGSeq (j + 1) ≤ (1 / 4 : ℝ) * (1 / 2) ^ j := by
  rw [soundVGSeq_succ]
  have hp : (1 : ℝ) / ((2 : ℝ) ^ (j + 2)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
    rw [pow_add]; simp only [one_div, mul_inv, inv_pow]; ring
  rw [← hp]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos j))

private lemma mul_soundVGSeq_succ (j : ℕ) :
    ((j : ℝ) + 1) * soundVGSeq (j + 1) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
  rw [soundVGSeq_succ]
  have hpos : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hp : (2 : ℝ) ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
  rw [show (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 by push_cast; ring, hp,
    show (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j = 1 / (4 * 2 ^ j) by simp only [one_div, inv_pow]; ring]
  field_simp [hpos]

theorem hasSum_mul_soundVGSeq : HasSum (fun i : ℕ ↦ (i : ℝ) * soundVGSeq i) (1 / 2) := by
  have hgeom : HasSum (fun j : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j) (1 / 2) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_left (1 / 4) using 1
    norm_num
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  exact hgeom.congr_fun fun j ↦ by push_cast; exact mul_soundVGSeq_succ j

theorem summable_mul_soundVGSeq : Summable (fun i : ℕ ↦ (i : ℝ) * soundVGSeq i) :=
  hasSum_mul_soundVGSeq.summable

theorem summable_min_mul_soundVGSeq (m : ℕ) :
    Summable (fun i : ℕ ↦ ((min i m : ℕ) : ℝ) * soundVGSeq i) :=
  summable_mul_soundVGSeq.of_nonneg_of_le
    (fun i ↦ mul_nonneg (Nat.cast_nonneg _) (soundVGSeq_nonneg i))
    (fun i ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left i m)) (soundVGSeq_nonneg i))

/-- Partial weighted sum `s_∞^m = ∑_{i ≥ 1} min(i, m) · s_i`. -/
noncomputable def soundVGPartial (m : ℕ) : ℝ :=
  ∑' i : ℕ, ((min i m : ℕ) : ℝ) * soundVGSeq i

/-- **Lemma (`lem-soundVG`)**: `1 > ∑_{i ≥ 1} i · s_i = 1 / 2 > ∑_{i ≥ 1} min(i, m) · s_i`
for every `m ≥ 1` (`BrinkeGraedelMrkonjic.tex` L1370–1375). -/
theorem lem_soundVG {m : ℕ} (hm : 1 ≤ m) :
    soundVGPartial m < 1 / 2 ∧ (1 / 2 : ℝ) = ∑' i : ℕ, (i : ℝ) * soundVGSeq i ∧
      soundVGPartial m < 1 := by
  have hsum : ∑' i : ℕ, (i : ℝ) * soundVGSeq i = 1 / 2 := hasSum_mul_soundVGSeq.tsum_eq
  have hlt : soundVGPartial m < ∑' i : ℕ, (i : ℝ) * soundVGSeq i :=
    (summable_min_mul_soundVGSeq m).tsum_lt_tsum (i := m + 1)
      (fun i ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left i m)) (soundVGSeq_nonneg i))
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) (soundVGSeq_pos (by omega)))
      summable_mul_soundVGSeq
  rw [hsum] at hlt
  exact ⟨hlt, hsum.symm, hlt.trans (by norm_num)⟩

private lemma exists_soundVGF_step (valPrev : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ valPrev ≤ soundVGPartial m + (k : ℝ) * soundVGSeq m := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((valPrev - soundVGPartial m) / soundVGSeq m)
  refine ⟨max k 1, le_max_right k 1, ?_⟩
  linarith [(div_lt_iff₀ (soundVGSeq_pos hm)).mp (hk.trans_le (Nat.cast_le.mpr (le_max_left k 1)))]

private lemma exists_soundVGF_one :
    ∃ k : ℕ, 1 ≤ k ∧ (1 / 2 : ℝ) < soundVGPartial 1 + (k : ℝ) * soundVGSeq 1 := by
  obtain ⟨k, hk1, hk2⟩ := exists_soundVGF_step (1 / 2 + soundVGSeq 1) 1 le_rfl
  exact ⟨k, hk1, lt_of_lt_of_le (by linarith [soundVGSeq_pos le_rfl]) hk2⟩

/-- Number of extra star leaves `f(m) ≥ 1` added to `v^m` (`BrinkeGraedelMrkonjic.tex` L1397–1399).
-/
noncomputable def soundVGF : ℕ → ℕ
  | 0 => 0
  | 1 => Nat.find exists_soundVGF_one
  | m + 2 => Nat.find (exists_soundVGF_step (soundVGPartial (m + 1) +
      (soundVGF (m + 1) : ℝ) * soundVGSeq (m + 1)) (m + 2) (by omega))

/-- Star-center valuation `s_∞^m + f(m) · s_m` at `v^m`. -/
noncomputable def soundVGVal (m : ℕ) : ℝ :=
  soundVGPartial m + (soundVGF m : ℝ) * soundVGSeq m

theorem one_le_soundVGF {m : ℕ} (hm : 1 ≤ m) : 1 ≤ soundVGF m := by
  rcases m with _ | _ | m
  · omega
  · exact (Nat.find_spec exists_soundVGF_one).1
  · exact (Nat.find_spec (exists_soundVGF_step _ (m + 2) (by omega))).1

private lemma soundVGVal_one_le : soundVGVal 1 ≤ 1 / 2 + soundVGSeq 1 := by
  have h1 : 1 ≤ soundVGF 1 := one_le_soundVGF le_rfl
  by_cases hgt : soundVGF 1 = 1
  · simp only [soundVGVal, hgt, Nat.cast_one, one_mul]; linarith [(lem_soundVG le_rfl).1]
  · have hmin := Nat.find_min exists_soundVGF_one (by omega : soundVGF 1 - 1 < soundVGF 1)
    have hnot : ¬ (1 / 2 : ℝ) < soundVGPartial 1 + ((soundVGF 1 - 1 : ℕ) : ℝ) * soundVGSeq 1 :=
      fun h ↦ hmin ⟨by omega, h⟩
    push Not at hnot
    have hc : (soundVGF 1 : ℝ) = ((soundVGF 1 - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel h1).symm
    rw [soundVGVal, hc]; linarith

private lemma soundVGVal_step {m : ℕ} (hm : 1 ≤ m) :
    soundVGVal m ≤ soundVGVal (m + 1) ∧
      soundVGVal (m + 1) ≤ max (1 / 2) (soundVGVal m) + soundVGSeq (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hspec := Nat.find_spec (exists_soundVGF_step (soundVGVal (k + 1)) (k + 2) (by omega))
  have h1pos : 1 ≤ soundVGF (k + 2) := one_le_soundVGF (by omega)
  refine ⟨hspec.2, ?_⟩
  by_cases h1 : soundVGF (k + 2) = 1
  · have hp := (lem_soundVG (by omega : 1 ≤ k + 2)).1
    have hval : soundVGVal (k + 2) = soundVGPartial (k + 2) + soundVGSeq (k + 2) := by
      simp [soundVGVal, h1]
    linarith [le_max_left (1 / 2 : ℝ) (soundVGVal (k + 1))]
  · have hmin := Nat.find_min (exists_soundVGF_step (soundVGVal (k + 1)) (k + 2) (by omega))
      (by omega : soundVGF (k + 2) - 1 < soundVGF (k + 2))
    have hnot : ¬ soundVGVal (k + 1) ≤ soundVGPartial (k + 2) +
        ((soundVGF (k + 2) - 1 : ℕ) : ℝ) * soundVGSeq (k + 2) := fun h ↦ hmin ⟨by omega, h⟩
    push Not at hnot
    have hc : (soundVGF (k + 2) : ℝ) = ((soundVGF (k + 2) - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel h1pos).symm
    have hv : soundVGVal (k + 2) = soundVGPartial (k + 2) +
        ((soundVGF (k + 2) - 1 : ℕ) : ℝ) * soundVGSeq (k + 2) + soundVGSeq (k + 2) := by
      rw [soundVGVal, hc]; ring
    linarith [le_max_right (1 / 2 : ℝ) (soundVGVal (k + 1))]

/-- **Repaired monotone chain (`BrinkeGraedelMrkonjic.tex` L1400)**:
`1 / 2 < soundVGVal m ≤ soundVGVal (m + 1) < 1` for every `m ≥ 1`. -/
theorem soundVGVal_spec {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) < soundVGVal m ∧ soundVGVal m ≤ soundVGVal (m + 1) ∧ soundVGVal m < 1 := by
  have hchain : ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) < soundVGVal n ∧ soundVGVal n ≤ soundVGVal (n + 1) ∧
      soundVGVal n ≤ 1 / 2 + ∑ j ∈ Finset.range n, soundVGSeq (j + 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hn with heq | hlt
      · obtain rfl : n = 0 := by omega
        exact ⟨(Nat.find_spec exists_soundVGF_one).2, (soundVGVal_step le_rfl).1,
          by simpa using soundVGVal_one_le⟩
      · obtain ⟨hgt, _, hbound⟩ := ih (by omega)
        have hs := soundVGVal_step (by omega : 1 ≤ n)
        have hmx : max (1 / 2 : ℝ) (soundVGVal n) = soundVGVal n := max_eq_right hgt.le
        refine ⟨hgt.trans_le hs.1, (soundVGVal_step (by omega)).1, ?_⟩
        rw [Finset.sum_range_succ]; linarith [hs.2, hmx]
  obtain ⟨h1, h2, h3⟩ := hchain m hm
  have hgeom : ∑ j ∈ Finset.range m, soundVGSeq (j + 1) ≤
      ∑ j ∈ Finset.range m, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j :=
    Finset.sum_le_sum fun j _ ↦ soundVGSeq_succ_le_geom j
  have hgs : ∑ j ∈ Finset.range m, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j =
      1 / 2 * (1 - (1 / 2 : ℝ) ^ m) := by rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]; ring
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  exact ⟨h1, h2, by linarith⟩

theorem soundVGVal_mono {m₁ m₂ : ℕ} (hm : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    soundVGVal m₁ ≤ soundVGVal m₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step _ hmk ih => exact ih.trans (soundVGVal_spec (hm.trans hmk)).2.1

/-- **L1400 Erratum counterexample**: the paper's claim that the chain `s_∞^m + f(m) · s_m`
is strictly bounded by `0.5` is false already at `m = 1` (`BrinkeGraedelMrkonjic.tex` L1400). -/
theorem soundVGVal_erratum_counterexample :
    ¬ (∀ m : ℕ, 1 ≤ m → soundVGVal m < 1 / 2) := fun h ↦ by
  linarith [h 1 le_rfl, (soundVGVal_spec le_rfl).1]

/-- Exposed relational vocabulary `{E}` with a single binary relation symbol. -/
abbrev graphLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Unit
    | _ => Empty

instance instIsRelationalGraphLang : graphLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instFiniteRelationsGraphLang : Finite (Σ k, graphLang.Relations k) :=
  Finite.of_equiv Unit ⟨fun _ ↦ ⟨2, ()⟩, fun _ ↦ (), fun _ ↦ rfl, fun ⟨2, _⟩ ↦ rfl⟩

/-- Block size of leaves `(m, i)` in `StarVertex` (`m, i ≥ 1` represented via `m, i`). -/
noncomputable def starBlockBound (m i : ℕ) : ℕ :=
  if i = m then m + soundVGF m else min i m

/-- Infinite disjoint union of finite-branching star graphs `V` (`BrinkeGraedelMrkonjic.tex`
L1403): `center m` represents `v^{m+1}` and `leaf m i j` represents `v^{m+1}_{i+1, j+1}`. -/
inductive StarVertex : Type
  | center (m : ℕ)
  | leaf (m i : ℕ) (j : Fin (starBlockBound (m + 1) (i + 1)))

/-- Extended universe `V' = V ∪ {v^ω} ∪ {v^ω_{i, j} : j ≤ i}` (`BrinkeGraedelMrkonjic.tex`
L1404). -/
inductive StarVertex' : Type
  | ofOld (v : StarVertex)
  | omegaCenter
  | omegaLeaf (i : ℕ) (j : Fin (i + 1))

private noncomputable def blockOfA : StarVertex → ℕ × ℕ
  | .center n => (n, 0)
  | .leaf n i _ => (n, i + 1)

private noncomputable def blockOfB : StarVertex' → Option ℕ × ℕ
  | .ofOld v => (some (blockOfA v).1, (blockOfA v).2)
  | .omegaCenter => (none, 0)
  | .omegaLeaf i _ => (none, i + 1)

private noncomputable def edgeByBlock {α : Type*} [DecidableEq α] :
    (α × ℕ) → (α × ℕ) → TropSemiring
  | (a₁, 0), (a₂, 0) => if a₁ = a₂ then 0 else 1
  | (a₁, 0), (a₂, i + 1) => if a₁ = a₂ then ⟨ENNReal.ofReal (soundVGSeq (i + 1))⟩ else 1
  | (_, _ + 1), _ => 0

private lemma edgeByBlock_congr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : α → β) (hg : Function.Injective g) (p₁ p₂ : α × ℕ) :
    edgeByBlock (g p₁.1, p₁.2) (g p₂.1, p₂.2) = edgeByBlock p₁ p₂ := by
  rcases p₁ with ⟨a₁, _ | k₁⟩ <;> rcases p₂ with ⟨a₂, _ | k₂⟩ <;> simp [edgeByBlock, hg.eq_iff]

/-- Tropical interpretation `π` on `StarVertex` (`BrinkeGraedelMrkonjic.tex` L1406–1412). -/
noncomputable def soundVGInterpA : Interp graphLang StarVertex TropSemiring where
  val l := by
    classical
    exact match l.arity, l.rel, l.args with
      | 2, (), args =>
        let w := edgeByBlock (blockOfA (args 0)) (blockOfA (args 1))
        if l.pos then w else if w = 0 then 1 else 0

/-- Tropical interpretation `π'` on `StarVertex'` (`BrinkeGraedelMrkonjic.tex` L1406–1412). -/
noncomputable def soundVGInterpB : Interp graphLang StarVertex' TropSemiring where
  val l := by
    classical
    exact match l.arity, l.rel, l.args with
      | 2, (), args =>
        let w := edgeByBlock (blockOfB (args 0)) (blockOfB (args 1))
        if l.pos then w else if w = 0 then 1 else 0

@[simp]
private lemma soundVGInterpA_apply (pos : Bool) (args : Fin 2 → StarVertex) :
    soundVGInterpA ⟨2, (), pos, args⟩ = by
      classical
      exact let w := edgeByBlock (blockOfA (args 0)) (blockOfA (args 1))
        if pos then w else if w = 0 then 1 else 0 := rfl

@[simp]
private lemma soundVGInterpB_apply (pos : Bool) (args : Fin 2 → StarVertex') :
    soundVGInterpB ⟨2, (), pos, args⟩ = by
      classical
      exact let w := edgeByBlock (blockOfB (args 0)) (blockOfB (args 1))
        if pos then w else if w = 0 then 1 else 0 := rfl

/-- Doubt-semiring interpretation `π` on `StarVertex` (`BrinkeGraedelMrkonjic.tex` L1406–1412). -/
noncomputable def soundVGDoubtInterpA : Interp graphLang StarVertex DoubtSemiring :=
  soundVGInterpA.mapVal tropToDoubtInfHom

/-- Doubt-semiring interpretation `π'` on `StarVertex'` (`BrinkeGraedelMrkonjic.tex` L1406–1412).
-/
noncomputable def soundVGDoubtInterpB : Interp graphLang StarVertex' DoubtSemiring :=
  soundVGInterpB.mapVal tropToDoubtInfHom

theorem soundVGInterpA_isModelDefining : soundVGInterpA.IsModelDefining := by
  classical rw [Interp.isModelDefining_iff]; rintro ⟨arity, rel, pos, args⟩
  match arity, rel with
  | 2, () =>
    change soundVGInterpA ⟨2, (), pos, args⟩ = 0 ↔ soundVGInterpA ⟨2, (), !pos, args⟩ ≠ 0
    cases pos <;> simp

theorem soundVGInterpB_isModelDefining : soundVGInterpB.IsModelDefining := by
  classical rw [Interp.isModelDefining_iff]; rintro ⟨arity, rel, pos, args⟩
  match arity, rel with
  | 2, () =>
    change soundVGInterpB ⟨2, (), pos, args⟩ = 0 ↔ soundVGInterpB ⟨2, (), !pos, args⟩ ≠ 0
    cases pos <;> simp

private lemma tropToDoubt_edgeByBlock_eq_zero_iff {α : Type*} [DecidableEq α]
    (p₁ p₂ : α × ℕ) : tropToDoubtInfHom (edgeByBlock p₁ p₂) = 0 ↔ edgeByBlock p₁ p₂ = 0 := by
  rcases p₁ with ⟨a₁, _ | k₁⟩ <;> rcases p₂ with ⟨a₂, _ | k₂⟩
  · by_cases h : a₁ = a₂ <;> simp [edgeByBlock, h]
  · by_cases h : a₁ = a₂
    · simp only [edgeByBlock, h, ↓reduceIte]
      have hle : soundVGSeq (k₂ + 1) ≤ 1 := soundVGSeq_le_one (k₂ + 1)
      have hlt : soundVGSeq (k₂ + 1) < 1 := by
        have := soundVGSeq_succ_le_geom k₂
        have : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k₂ ≤ 1 / 4 :=
          mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
        linarith
      constructor
      · intro h0
        have hv := congrArg DoubtSemiring.val h0
        simp only [tropToDoubtInfHom_val, min_eq_left (ENNReal.ofReal_le_one.mpr hle),
          ENNReal.toReal_ofReal (soundVGSeq_nonneg _), DoubtSemiring.zero_val] at hv
        linarith
      · intro h0; exact absurd (congrArg TropSemiring.cost h0) (by simp)
    · simp [edgeByBlock, h]
  · simp [edgeByBlock]
  · simp [edgeByBlock]

private lemma soundVGDoubt_isModelDefining {V α : Type*} [DecidableEq α] (blk : V → α × ℕ)
    (π : Interp graphLang V TropSemiring) (hπ : π.IsModelDefining)
    (happly : ∀ pos args, π ⟨2, (), pos, args⟩ = by
      classical exact let w := edgeByBlock (blk (args 0)) (blk (args 1))
        if pos then w else if w = 0 then 1 else 0) :
    (π.mapVal tropToDoubtInfHom).IsModelDefining := by
  classical rw [Interp.isModelDefining_iff]; rintro ⟨arity, rel, pos, args⟩
  match arity, rel with
  | 2, () =>
    have hz (p' : Bool) (ag' : Fin 2 → V) :
        tropToDoubtInfHom (π ⟨2, (), p', ag'⟩) = 0 ↔ π ⟨2, (), p', ag'⟩ = 0 := by
      cases p' <;> rw [happly]
      · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp
      · exact tropToDoubt_edgeByBlock_eq_zero_iff (blk (ag' 0)) (blk (ag' 1))
    have hmd := (Interp.isModelDefining_iff.mp hπ) ⟨2, (), pos, args⟩
    simp only [Interp.mapVal_apply]
    exact (hz pos args).trans (hmd.trans (not_congr (hz (!pos) args)).symm)

theorem soundVGDoubtInterpA_isModelDefining : soundVGDoubtInterpA.IsModelDefining :=
  soundVGDoubt_isModelDefining blockOfA soundVGInterpA soundVGInterpA_isModelDefining
    soundVGInterpA_apply

theorem soundVGDoubtInterpB_isModelDefining : soundVGDoubtInterpB.IsModelDefining :=
  soundVGDoubt_isModelDefining blockOfB soundVGInterpB soundVGInterpB_isModelDefining
    soundVGInterpB_apply

private def soundVGPsi : NNFFormula graphLang 1 :=
  .all (.disj (.eq 0 1) (.lit ⟨2, (), true, id⟩))

/-- Separating rank-2 formula `∃ x ∀ y (x = y ∨ E x y)` (`BrinkeGraedelMrkonjic.tex` L1413). -/
def soundVGWitness : NNFFormula graphLang 0 := .ex soundVGPsi

@[simp]
theorem qr_soundVGWitness : soundVGWitness.qr = 2 := by simp [soundVGWitness, soundVGPsi]

private lemma starBlockBound_succ_term (m i : ℕ) :
    (starBlockBound (m + 1) (i + 1) : ℝ) * soundVGSeq (i + 1) =
      ((min (i + 1) (m + 1) : ℕ) : ℝ) * soundVGSeq (i + 1) +
        if i = m then (soundVGF (m + 1) : ℝ) * soundVGSeq (m + 1) else 0 := by
  by_cases him : i = m
  · subst him; simp [starBlockBound, Nat.cast_add, add_mul]
  · simp [starBlockBound, him]

private lemma hasSum_starBlockBound (m : ℕ) :
    HasSum (fun i : ℕ ↦ (starBlockBound (m + 1) (i + 1) : ℝ) * soundVGSeq (i + 1))
      (soundVGVal (m + 1)) := by
  have h1 : HasSum (fun i : ℕ ↦ ((min (i + 1) (m + 1) : ℕ) : ℝ) * soundVGSeq (i + 1))
      (soundVGPartial (m + 1)) := by
    have hs := (summable_min_mul_soundVGSeq (m + 1)).hasSum
    rw [← hasSum_nat_add_iff' 1] at hs
    simpa [soundVGSeq_zero, soundVGPartial] using hs
  simpa [soundVGVal, starBlockBound_succ_term] using
    h1.add (hasSum_ite_eq m ((soundVGF (m + 1) : ℝ) * soundVGSeq (m + 1)))

private lemma iSup_ofReal_block_eq {V : Type*} (idx : V → Option ℕ) (w : ℕ → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (cardAt : ℕ → ℕ) (fib : ∀ i : ℕ, Fin (cardAt i) → V)
    (hfib_inj : ∀ ⦃i₁ i₂ j₁ j₂⦄, fib i₁ j₁ = fib i₂ j₂ → i₁ = i₂ ∧ HEq j₁ j₂)
    (hfib_idx : ∀ i j, idx (fib i j) = some i)
    (hidx : ∀ v : V, idx v = none ∨ ∃ i j, v = fib i j)
    {L : ℝ} (hsum : HasSum (fun i ↦ (cardAt i : ℝ) * w i) L) :
    (⨆ s : Finset V, ∑ v ∈ s, ENNReal.ofReal (match idx v with | some i => w i | none => 0)) =
      ENNReal.ofReal L := by
  classical
  let g (v : V) : ℝ := match idx v with | some i => w i | none => 0
  have hg0 : ∀ v, 0 ≤ g v := fun v ↦ by cases h : idx v <;> simp [g, h, hw0]
  have hS_N (N : ℕ) :
      let S_N : Finset V :=
        (Finset.range N).biUnion fun i ↦ (Finset.univ : Finset (Fin (cardAt i))).image (fib i)
      ∑ v ∈ S_N, g v = ∑ i ∈ Finset.range N, (cardAt i : ℝ) * w i := by
    dsimp only
    rw [Finset.sum_biUnion fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_image (fun j₁ _ j₂ _ heq ↦ eq_of_heq (hfib_inj heq).2)]
      simp [g, hfib_idx]
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (hfib_inj heq.symm).1
  refine le_antisymm (iSup_le fun s ↦ ?_) ?_
  · let N : ℕ := 1 + s.sup fun v ↦ match idx v with | some i => i | none => 0
    let S_N : Finset V :=
      (Finset.range N).biUnion fun i ↦ (Finset.univ : Finset (Fin (cardAt i))).image (fib i)
    have hsub : s.filter (fun v ↦ (idx v).isSome) ⊆ S_N := fun v hv ↦ by
      obtain ⟨hvs, hvis⟩ := Finset.mem_filter.mp hv
      rcases hidx v with hnone | ⟨i, j, rfl⟩
      · simp [hnone] at hvis
      · have hsup :=
          Finset.le_sup (f := fun u : V ↦ match idx u with | some k => k | none => 0) hvs
        rw [hfib_idx] at hsup
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by dsimp at hsup; omega),
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
    have hfilt : ∑ v ∈ s, g v = ∑ v ∈ s.filter (fun v ↦ (idx v).isSome), g v := by
      symm; refine Finset.sum_filter_of_ne fun v _ hv ↦ ?_
      cases h : idx v <;> [simp [g, h] at hv; simp]
    have hle : ∑ v ∈ s, g v ≤ ∑ i ∈ Finset.range N, (cardAt i : ℝ) * w i :=
      hfilt ▸ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hg0 v).trans_eq (hS_N N)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hg0 _]
    exact ENNReal.ofReal_le_ofReal (hle.trans <| hsum.summable.sum_le_tsum (Finset.range N)
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw0 i)) |>.trans_eq hsum.tsum_eq)
  · have ht : Filter.Tendsto (fun N : ℕ ↦
        ENNReal.ofReal (∑ i ∈ Finset.range N, (cardAt i : ℝ) * w i))
        Filter.atTop (nhds (ENNReal.ofReal L)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum.tendsto_sum_nat
    refine le_of_tendsto ht (Filter.Eventually.of_forall fun N ↦ ?_)
    rw [← hS_N N, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hg0 _]
    exact le_iSup (fun s : Finset V ↦ ∑ v ∈ s, ENNReal.ofReal (g v)) _

private lemma eval_psi_step_eq {V : Type*} (π : Interp graphLang V TropSemiring) (x y : V) :
    π.eval (.disj (.eq 0 1) (.lit ⟨2, (), true, id⟩))
      (Fin.snoc (α := fun _ ↦ V) (Fin.snoc Fin.elim0 x) y) =
      @ite _ (x = y) (Classical.propDecidable _) 1 (π ⟨2, (), true, ![x, y]⟩) := by
  have h0 : Fin.snoc (α := fun _ ↦ V) (Fin.snoc Fin.elim0 x) y 0 = x := by
    rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc,
      show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  have h1 : Fin.snoc (α := fun _ ↦ V) (Fin.snoc Fin.elim0 x) y 1 = y := by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  have h2 : InstLiteral.map (Fin.snoc (α := fun _ ↦ V) (Fin.snoc Fin.elim0 x) y)
      (⟨2, (), true, id⟩ : InstLiteral graphLang (Fin 2)) = ⟨2, (), true, ![x, y]⟩ := by
    apply InstLiteral.ext <;> [rfl; rfl; rfl;
      exact heq_of_eq (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1])]
  rw [Interp.eval_disj, Interp.eval_eq, Interp.eval_lit, h0, h1, h2]
  by_cases h : x = y
  · simp only [h, ↓reduceIte]; exact TropSemiring.ext (by simp)
  · simp only [h, ↓reduceIte, zero_add]

private lemma eval_psi_star_center {V α : Type*} [DecidableEq α]
    (π : Interp graphLang V TropSemiring) (blk : V → α × ℕ)
    (hpos : ∀ x y, π ⟨2, (), true, ![x, y]⟩ = edgeByBlock (blk x) (blk y))
    {c : V} {a₀ : α} (hc : blk c = (a₀, 0))
    (idx : V → Option ℕ) (cardAt : ℕ → ℕ) (fib : ∀ i : ℕ, Fin (cardAt i) → V)
    (hfib_inj : ∀ ⦃i₁ i₂ j₁ j₂⦄, fib i₁ j₁ = fib i₂ j₂ → i₁ = i₂ ∧ HEq j₁ j₂)
    (hfib_idx : ∀ i j, idx (fib i j) = some i)
    (hblk_some : ∀ v i, idx v = some i → blk v = (a₀, i + 1))
    (hblk_none : ∀ v, idx v = none → v ≠ c → (blk v).1 ≠ a₀)
    (hidx : ∀ v : V, idx v = none ∨ ∃ i j, v = fib i j)
    {L : ℝ} (hsum : HasSum (fun i ↦ (cardAt i : ℝ) * soundVGSeq (i + 1)) L) :
    (π.eval soundVGPsi (Fin.snoc Fin.elim0 c)).cost = ENNReal.ofReal L := by
  rw [soundVGPsi, Interp.eval_all, iprod_tropSemiring_cost]
  have hterm (y : V) :
      (π.eval (.disj (.eq 0 1) (.lit ⟨2, (), true, id⟩))
        (Fin.snoc (α := fun _ ↦ V) (Fin.snoc Fin.elim0 c) y)).cost =
        ENNReal.ofReal (match idx y with | some i => soundVGSeq (i + 1) | none => 0) := by
    rw [eval_psi_step_eq]
    cases hy : idx y with
    | none =>
      by_cases hcy : c = y
      · simp [hcy]
      · simp only [hcy, ↓reduceIte, hpos, hc]
        have hne : a₀ ≠ (blk y).1 := fun h ↦ hblk_none y hy (Ne.symm hcy) h.symm
        rcases hby : blk y with ⟨a₁, _ | k⟩ <;>
          simp [edgeByBlock, show a₀ ≠ a₁ by rwa [hby] at hne]
    | some i =>
      have hby := hblk_some y i hy
      have hcy : c ≠ y := fun h ↦ by rw [← h, hc] at hby; simp at hby
      simp [hcy, hpos, hc, hby, edgeByBlock]
  simp only [hterm]
  exact iSup_ofReal_block_eq idx (fun i ↦ soundVGSeq (i + 1))
    (fun i ↦ soundVGSeq_nonneg (i + 1)) cardAt fib hfib_inj hfib_idx hidx hsum

private lemma soundVGInterpA_eval_psi_center (n : ℕ) :
    (soundVGInterpA.eval soundVGPsi (Fin.snoc Fin.elim0 (.center n))).cost =
      ENNReal.ofReal (soundVGVal (n + 1)) := by
  let idx : StarVertex → Option ℕ | .leaf n' i _ => if n' = n then some i else none | _ => none
  refine eval_psi_star_center soundVGInterpA blockOfA (fun _ _ ↦ by simp [soundVGInterpA_apply])
    rfl idx (fun i ↦ starBlockBound (n + 1) (i + 1)) (fun i j ↦ .leaf n i j)
    (fun _ _ _ _ h ↦ by cases h; exact ⟨rfl, HEq.rfl⟩) (fun _ _ ↦ by simp [idx])
    (fun v i hv ↦ by
      cases v with
      | center _ => simp [idx] at hv
      | leaf n' i' _ => dsimp [idx] at hv; split_ifs at hv with h; subst h; cases hv; rfl)
    (fun v hv hne ↦ by
      cases v with
      | center n' => exact fun h ↦ hne (congrArg StarVertex.center h)
      | leaf n' _ _ => intro h; simp [blockOfA] at h; simp [idx, h] at hv)
    (fun v : StarVertex ↦ by
      cases v with
      | center _ => exact Or.inl rfl
      | leaf n' i j =>
        by_cases h : n' = n
        · subst h; exact Or.inr ⟨i, j, rfl⟩
        · exact Or.inl (by simp [idx, h]))
    (hasSum_starBlockBound n)

private lemma soundVGInterpA_eval_psi_leaf (n i : ℕ)
    (j : Fin (starBlockBound (n + 1) (i + 1))) :
    soundVGInterpA.eval soundVGPsi (Fin.snoc Fin.elim0 (.leaf n i j)) = 0 := by
  rw [soundVGPsi, Interp.eval_all]
  refine iprod_eq_zero_of_exists_zero ⟨.center 0, ?_⟩
  rw [eval_psi_step_eq]; simp [blockOfA, edgeByBlock]

private lemma soundVGInterpB_eval_psi_oldCenter (n : ℕ) :
    (soundVGInterpB.eval soundVGPsi (Fin.snoc Fin.elim0 (.ofOld (.center n)))).cost =
      ENNReal.ofReal (soundVGVal (n + 1)) := by
  let idx : StarVertex' → Option ℕ
    | .ofOld (.leaf n' i _) => if n' = n then some i else none
    | _ => none
  refine eval_psi_star_center soundVGInterpB blockOfB (fun _ _ ↦ by simp [soundVGInterpB_apply])
    rfl idx (fun i ↦ starBlockBound (n + 1) (i + 1)) (fun i j ↦ .ofOld (.leaf n i j))
    (fun _ _ _ _ h ↦ by cases h; exact ⟨rfl, HEq.rfl⟩) (fun _ _ ↦ by simp [idx])
    (fun v i hv ↦ by
      rcases v with ⟨_ | ⟨n', _, _⟩⟩ | _ | ⟨_, _⟩
      · simp [idx] at hv
      · dsimp [idx] at hv; split_ifs at hv with h; subst h; cases hv; rfl
      · simp [idx] at hv
      · simp [idx] at hv)
    (fun v hv hne ↦ by
      rcases v with ⟨n' | ⟨n', _, _⟩⟩ | _ | ⟨_, _⟩ <;> intro h
      · simp only [blockOfB, blockOfA, Option.some.injEq] at h; exact hne (by subst h; rfl)
      · simp only [blockOfB, blockOfA, Option.some.injEq] at h
        simp only [idx, h, ↓reduceIte, reduceCtorEq] at hv
      · simp [blockOfB] at h
      · simp [blockOfB] at h)
    (fun v : StarVertex' ↦ by
      rcases v with ⟨_ | ⟨n', i, j⟩⟩ | _ | ⟨_, _⟩
      · exact Or.inl rfl
      · by_cases h : n' = n
        · subst h; exact Or.inr ⟨i, j, rfl⟩
        · exact Or.inl (by simp [idx, h])
      · exact Or.inl rfl
      · exact Or.inl rfl)
    (hasSum_starBlockBound n)

private lemma soundVGInterpB_eval_psi_omegaCenter :
    (soundVGInterpB.eval soundVGPsi (Fin.snoc Fin.elim0 .omegaCenter)).cost =
      ENNReal.ofReal (1 / 2) := by
  let idx : StarVertex' → Option ℕ | .omegaLeaf i _ => some i | _ => none
  have hsum : HasSum (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) * soundVGSeq (i + 1)) (1 / 2) := by
    have h := hasSum_mul_soundVGSeq; rw [← hasSum_nat_add_iff' 1] at h
    simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] using h
  refine eval_psi_star_center soundVGInterpB blockOfB (fun _ _ ↦ by simp [soundVGInterpB_apply])
    rfl idx (fun i ↦ i + 1) (fun i j ↦ .omegaLeaf i j)
    (fun _ _ _ _ h ↦ by cases h; exact ⟨rfl, HEq.rfl⟩) (fun _ _ ↦ rfl)
    (fun v i hv ↦ by
      rcases v with ⟨_ | ⟨_, _, _⟩⟩ | _ | ⟨i', _⟩
      · simp [idx] at hv
      · simp [idx] at hv
      · simp [idx] at hv
      · dsimp [idx] at hv; cases hv; rfl)
    (fun v hv hne ↦ by
      rcases v with ⟨_ | ⟨_, _, _⟩⟩ | _ | ⟨_, _⟩ <;> intro h
      · simp [blockOfB] at h
      · simp [blockOfB] at h
      · exact hne rfl
      · simp [idx] at hv)
    (fun v ↦ by
      rcases v with ⟨_ | ⟨_, _, _⟩⟩ | _ | ⟨i, j⟩ <;> [exact Or.inl rfl; exact Or.inl rfl;
        exact Or.inl rfl; exact Or.inr ⟨i, j, rfl⟩])
    hsum

private lemma soundVGInterpB_eval_psi_leaf (v : StarVertex')
    (hv : v ≠ .omegaCenter ∧ ∀ n, v ≠ .ofOld (.center n)) :
    soundVGInterpB.eval soundVGPsi (Fin.snoc Fin.elim0 v) = 0 := by
  rw [soundVGPsi, Interp.eval_all]
  refine iprod_eq_zero_of_exists_zero ⟨.omegaCenter, ?_⟩
  rw [eval_psi_step_eq]
  rcases v with ⟨n | ⟨n, i, j⟩⟩ | _ | ⟨i, j⟩
  · exact False.elim (hv.2 n rfl)
  · simp [hv.1, blockOfB, blockOfA, edgeByBlock]
  · exact False.elim (hv.1 rfl)
  · simp [hv.1, blockOfB, edgeByBlock]

theorem soundVG_witness_eval_trop :
    soundVGInterpA.eval soundVGWitness Fin.elim0 = ⟨ENNReal.ofReal (soundVGVal 1)⟩ ∧
      soundVGInterpB.eval soundVGWitness Fin.elim0 = ⟨ENNReal.ofReal (1 / 2)⟩ := by
  refine ⟨TropSemiring.ext ?_, TropSemiring.ext ?_⟩ <;>
    rw [soundVGWitness, Interp.eval_ex, isum_tropSemiring_cost]
  · refine le_antisymm ?_ (le_iInf fun v ↦ ?_)
    · simpa [soundVGInterpA_eval_psi_center 0] using
        iInf_le (fun x ↦ (soundVGInterpA.eval soundVGPsi (Fin.snoc Fin.elim0 x)).cost) (.center 0)
    · cases v with
      | center n =>
        rw [soundVGInterpA_eval_psi_center n]
        exact ENNReal.ofReal_le_ofReal (soundVGVal_mono le_rfl (by omega))
      | leaf n i j => rw [soundVGInterpA_eval_psi_leaf n i j]; simp
  · refine le_antisymm ?_ (le_iInf fun v ↦ ?_)
    · simpa [soundVGInterpB_eval_psi_omegaCenter] using
        iInf_le (fun x ↦ (soundVGInterpB.eval soundVGPsi (Fin.snoc Fin.elim0 x)).cost) .omegaCenter
    · rcases v with ⟨n | ⟨n, i, j⟩⟩ | _ | ⟨i, j⟩
      · rw [soundVGInterpB_eval_psi_oldCenter n]
        exact ENNReal.ofReal_le_ofReal
          ((soundVGVal_spec le_rfl).1.le.trans (soundVGVal_mono le_rfl (by omega)))
      · rw [soundVGInterpB_eval_psi_leaf _ (by simp)]; simp
      · rw [soundVGInterpB_eval_psi_omegaCenter]
      · rw [soundVGInterpB_eval_psi_leaf _ (by simp)]; simp

theorem soundVG_witness_eval_doubt :
    soundVGDoubtInterpA.eval soundVGWitness Fin.elim0 =
      ⟨soundVGVal 1, by linarith [(soundVGVal_spec le_rfl).1],
        (soundVGVal_spec le_rfl).2.2.le⟩ ∧
    soundVGDoubtInterpB.eval soundVGWitness Fin.elim0 = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  refine ⟨DoubtSemiring.ext ?_, DoubtSemiring.ext ?_⟩
  · rw [soundVGDoubtInterpA, ← Interp.eval_comp, soundVG_witness_eval_trop.1,
      tropToDoubtInfHom_val,
      min_eq_left (ENNReal.ofReal_le_one.mpr (soundVGVal_spec le_rfl).2.2.le),
      ENNReal.toReal_ofReal (by linarith [(soundVGVal_spec le_rfl).1])]
  · rw [soundVGDoubtInterpB, ← Interp.eval_comp, soundVG_witness_eval_trop.2,
      tropToDoubtInfHom_val, min_eq_left (ENNReal.ofReal_le_one.mpr (by norm_num)),
      ENNReal.toReal_ofReal (by norm_num)]

theorem not_elemEquiv_soundVG_trop :
    ¬ Interp.RankEquiv 2 soundVGInterpA Fin.elim0 soundVGInterpB Fin.elim0 ∧
      ¬ Interp.ElemEquiv soundVGInterpA Fin.elim0 soundVGInterpB Fin.elim0 := by
  have hne : soundVGInterpA.eval soundVGWitness Fin.elim0 ≠
      soundVGInterpB.eval soundVGWitness Fin.elim0 := fun heq ↦ by
    have hc := congrArg TropSemiring.cost heq
    rw [soundVG_witness_eval_trop.1, soundVG_witness_eval_trop.2] at hc
    exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith [(soundVGVal_spec le_rfl).1])).mpr
      (soundVGVal_spec le_rfl).1).ne' hc
  have hr : ¬ Interp.RankEquiv 2 soundVGInterpA Fin.elim0 soundVGInterpB Fin.elim0 := fun hr ↦
    hne ((Interp.rankEquiv_def 2 _ _ _ _).mp hr soundVGWitness (by simp))
  exact ⟨hr, fun he ↦ hr ((Interp.elemEquiv_iff_forall_rankEquiv.mp he) 2)⟩

theorem not_elemEquiv_soundVG_doubt :
    ¬ Interp.RankEquiv 2 soundVGDoubtInterpA Fin.elim0 soundVGDoubtInterpB Fin.elim0 ∧
      ¬ Interp.ElemEquiv soundVGDoubtInterpA Fin.elim0 soundVGDoubtInterpB Fin.elim0 := by
  have hne : soundVGDoubtInterpA.eval soundVGWitness Fin.elim0 ≠
      soundVGDoubtInterpB.eval soundVGWitness Fin.elim0 := fun heq ↦ by
    have hv := congrArg DoubtSemiring.val heq
    rw [soundVG_witness_eval_doubt.1, soundVG_witness_eval_doubt.2] at hv
    linarith [(soundVGVal_spec le_rfl).1]
  have hr : ¬ Interp.RankEquiv 2 soundVGDoubtInterpA Fin.elim0 soundVGDoubtInterpB Fin.elim0 :=
    fun hr ↦ hne ((Interp.rankEquiv_def 2 _ _ _ _).mp hr soundVGWitness (by simp))
  exact ⟨hr, fun he ↦ hr ((Interp.elemEquiv_iff_forall_rankEquiv.mp he) 2)⟩

private def blockShift (m : ℕ) : ℕ ≃ Option ℕ where
  toFun n := if n < m then some n else if n = m then none else some (n - 1)
  invFun | none => m | some k => if k < m then k else k + 1
  left_inv n := by
    by_cases h1 : n < m
    · simp [h1]
    · by_cases h2 : n = m
      · subst h2; simp
      · have : ¬ (n - 1 < m) := by omega
        simp only [h1, h2, ↓reduceIte, this]; omega
  right_inv q := by
    rcases q with _ | k
    · simp
    · by_cases hk : k < m
      · simp [hk]
      · simp [hk, show k + 1 ≠ m by omega, show ¬ (k + 1 < m) by omega]

@[simp] private lemma blockShift_lt {m n : ℕ} (h : n < m) : blockShift m n = some n := by
  simp [blockShift, h]
@[simp] private lemma blockShift_eq (m : ℕ) : blockShift m m = none := by simp [blockShift]
@[simp] private lemma blockShift_gt {m n : ℕ} (h : m < n) : blockShift m n = some (n - 1) := by
  simp [blockShift, show ¬ (n < m) by omega, show n ≠ m by omega]

private noncomputable abbrev blockCardA : ℕ × ℕ → ℕ
  | (_, 0) => 1
  | (n, i + 1) => starBlockBound (n + 1) (i + 1)

private noncomputable abbrev blockCardB : Option ℕ × ℕ → ℕ
  | (_, 0) => 1
  | (some n, i + 1) => starBlockBound (n + 1) (i + 1)
  | (none, i + 1) => i + 1

private noncomputable def fiberAEquiv (p : ℕ × ℕ) :
    {v : StarVertex // blockOfA v = p} ≃ Fin (blockCardA p) where
  toFun v := match p, v with
    | (_, 0), _ => 0
    | (_, _ + 1), ⟨.center _, hv⟩ => absurd hv (by simp [blockOfA])
    | (_, _ + 1), ⟨.leaf _ _ j, hv⟩ => ⟨j.1, by
        obtain ⟨rfl, hi⟩ := Prod.mk.inj hv; obtain rfl := Nat.succ.inj hi; exact j.2⟩
  invFun := match p with
    | (n, 0) => fun _ ↦ ⟨.center n, rfl⟩
    | (n, i + 1) => fun j ↦ ⟨.leaf n i j, rfl⟩
  left_inv := by rintro ⟨v, rfl⟩; cases v <;> rfl
  right_inv j := by
    rcases p with ⟨_, _ | _⟩ <;> [exact Subsingleton.elim _ _; exact Fin.ext rfl]

private noncomputable def fiberBEquiv (q : Option ℕ × ℕ) :
    {w : StarVertex' // blockOfB w = q} ≃ Fin (blockCardB q) where
  toFun w := match q, w with
    | (_, 0), _ => 0
    | (some _, _ + 1), ⟨.ofOld (.center _), hw⟩ => absurd hw (by simp [blockOfB, blockOfA])
    | (some _, _ + 1), ⟨.ofOld (.leaf _ _ j), hw⟩ => ⟨j.1, by
        obtain ⟨h1, hi⟩ := Prod.mk.inj hw; cases h1; obtain rfl := Nat.succ.inj hi; exact j.2⟩
    | (some _, _ + 1), ⟨.omegaCenter, hw⟩ => absurd hw (by simp [blockOfB])
    | (some _, _ + 1), ⟨.omegaLeaf _ _, hw⟩ => absurd hw (by simp [blockOfB])
    | (none, _ + 1), ⟨.ofOld (.center _), hw⟩ => absurd hw (by simp [blockOfB, blockOfA])
    | (none, _ + 1), ⟨.ofOld (.leaf _ _ _), hw⟩ => absurd hw (by simp [blockOfB, blockOfA])
    | (none, _ + 1), ⟨.omegaCenter, hw⟩ => absurd hw (by simp [blockOfB])
    | (none, _ + 1), ⟨.omegaLeaf _ j, hw⟩ => ⟨j.1, by
        obtain ⟨_, hi⟩ := Prod.mk.inj hw; obtain rfl := Nat.succ.inj hi; exact j.2⟩
  invFun := match q with
    | (some n, 0) => fun _ ↦ ⟨.ofOld (.center n), rfl⟩
    | (none, 0) => fun _ ↦ ⟨.omegaCenter, rfl⟩
    | (some n, i + 1) => fun j ↦ ⟨.ofOld (.leaf n i j), rfl⟩
    | (none, i + 1) => fun j ↦ ⟨.omegaLeaf i j, rfl⟩
  left_inv := by rintro ⟨w, rfl⟩; rcases w with ⟨_ | _⟩ | _ | ⟨_, _⟩ <;> rfl
  right_inv j := by
    rcases q with ⟨_ | _, _ | _⟩ <;>
      [exact Subsingleton.elim _ _; exact Fin.ext rfl;
       exact Subsingleton.elim _ _; exact Fin.ext rfl]

private lemma block_card_match (m : ℕ) (p : ℕ × ℕ) :
    blockCardA p = blockCardB (blockShift m p.1, p.2) ∨
      (m ≤ blockCardA p ∧ m ≤ blockCardB (blockShift m p.1, p.2)) := by
  rcases p with ⟨n, _ | i⟩
  · left; rfl
  · rcases lt_trichotomy n m with hlt | hEq | hgt
    · left; simp only [blockShift_lt hlt, blockCardA, blockCardB]
    · rw [hEq]; simp only [blockShift_eq, blockCardA, blockCardB]
      by_cases him : i < m
      · left; dsimp only [starBlockBound]; rw [ite_eq_right_iff.mpr (by omega)]; omega
      · right; refine ⟨?_, by omega⟩; dsimp only [starBlockBound]; split_ifs
        · have := one_le_soundVGF (by omega : 1 ≤ m + 1); omega
        · omega
    · simp only [blockShift_gt hgt, blockCardA, blockCardB]
      rw [show n - 1 + 1 = n by omega]
      by_cases him : i < m
      · left; dsimp only [starBlockBound]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; omega
      · right; refine ⟨?_, ?_⟩ <;> dsimp only [starBlockBound] <;> split_ifs
        · have := one_le_soundVGF (by omega : 1 ≤ n + 1); omega
        · omega
        · have := one_le_soundVGF (by omega : 1 ≤ n); omega
        · omega

private lemma exists_fresh_of_block_match {A B P Q : Type*} {m k nA nB : ℕ}
    (pA : A → P) (pB : B → Q) (g : P ≃ Q) (a : Fin k → A) (b : Fin k → B)
    (heq : ∀ i j : Fin k, a i = a j ↔ b i = b j)
    (hcomp : ∀ i : Fin k, g (pA (a i)) = pB (b i))
    (hk : k < m) (x : A)
    (eA : {u : A // pA u = pA x} ≃ Fin nA) (eB : {v : B // pB v = g (pA x)} ≃ Fin nB)
    (hcard : nA = nB ∨ (m ≤ nA ∧ m ≤ nB)) :
    ∃ y : B, (∀ i j : Fin (k + 1),
      Fin.snoc (α := fun _ ↦ A) a x i = Fin.snoc (α := fun _ ↦ A) a x j ↔
      Fin.snoc (α := fun _ ↦ B) b y i = Fin.snoc (α := fun _ ↦ B) b y j) ∧
      g (pA x) = pB y := by
  classical
  have hsnoc {y : B} (hiff : ∀ i : Fin k, a i = x ↔ b i = y) :
      ∀ i j : Fin (k + 1),
        Fin.snoc (α := fun _ ↦ A) a x i = Fin.snoc (α := fun _ ↦ A) a x j ↔
        Fin.snoc (α := fun _ ↦ B) b y i = Fin.snoc (α := fun _ ↦ B) b y j := fun i j ↦ by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · simp only [Fin.snoc_last, iff_self]
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [eq_comm, hiff, eq_comm]
    · simp only [Fin.snoc_castSucc, Fin.snoc_last, hiff]
    · simp only [Fin.snoc_castSucc, heq]
  by_cases hmem : ∃ i : Fin k, a i = x
  · obtain ⟨i₀, hi₀⟩ := hmem
    exact ⟨b i₀, hsnoc fun i ↦ hi₀ ▸ heq i i₀, hi₀ ▸ hcomp i₀⟩
  · push Not at hmem
    let SA := {u : A // pA u = pA x}
    let SB := {v : B // pB v = g (pA x)}
    let _ : Fintype SA := Fintype.ofEquiv _ eA.symm
    let _ : Fintype SB := Fintype.ofEquiv _ eB.symm
    have hcardA : Fintype.card SA = nA := by simpa using Fintype.card_congr eA
    have hcardB : Fintype.card SB = nB := by simpa using Fintype.card_congr eB
    let usedB : Finset SB := Finset.univ.filter fun v : SB ↦ ∃ i : Fin k, b i = v.1
    have husedB_lt : usedB.card < Fintype.card SB := by
      rcases hcard with hEq | ⟨_, hmB⟩
      · let usedA : Finset SA := Finset.univ.filter fun u : SA ↦ ∃ i : Fin k, a i = u.1
        have hA_lt : usedA.card < Fintype.card SA := by
          refine Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp (hsub (Finset.mem_univ (⟨x, rfl⟩ : SA)))).2
          exact hmem i hi
        have hAB : usedA.card = usedB.card := Finset.card_bij
          (fun u hu ↦ ⟨b (Finset.mem_filter.mp hu).2.choose,
            (hcomp _).symm.trans (congrArg g (by
              rw [(Finset.mem_filter.mp hu).2.choose_spec]; exact u.2))⟩)
          (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, rfl⟩⟩)
          (fun u₁ hu₁ u₂ hu₂ h ↦ Subtype.ext <|
            (Finset.mem_filter.mp hu₁).2.choose_spec.symm.trans <|
              ((heq _ _).mpr (congrArg Subtype.val h)).trans
                (Finset.mem_filter.mp hu₂).2.choose_spec)
          (fun v hv ↦ by
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hv).2
            have hui : pA (a i) = pA x := g.injective ((hcomp i).trans (hi ▸ v.2))
            let u₀ : SA := ⟨a i, hui⟩
            have hu₀ : u₀ ∈ usedA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
            refine ⟨u₀, hu₀, Subtype.ext ?_⟩
            have ha := (Finset.mem_filter.mp hu₀).2.choose_spec
            exact ((heq _ i).mp ha).trans hi)
        omega
      · have hle : usedB.card ≤ (Finset.range k).card := Finset.card_le_card_of_injOn
          (fun v ↦ if hv : ∃ i : Fin k, b i = v.1 then hv.choose.1 else 0)
          (fun _ hv ↦ by
            have h1 := (Finset.mem_filter.mp hv).2
            simp only [h1, ↓reduceDIte]
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr h1.choose.isLt))
          fun v₁ hv₁ v₂ hv₂ h ↦ by
            have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
            simp only [h1, ↓reduceDIte, h2] at h
            exact Subtype.ext <|
              h1.choose_spec.symm.trans (congrArg b (Fin.ext h) |>.trans h2.choose_spec)
        simp only [Finset.card_range] at hle; omega
    have hnot : ∃ y : SB, y ∉ usedB := by
      by_contra hall; push Not at hall
      have := (Finset.card_univ (α := SB)).symm.le.trans (Finset.card_le_card fun y _ ↦ hall y)
      omega
    obtain ⟨⟨y, hy⟩, hynot⟩ := hnot
    exact ⟨y, hsnoc fun i ↦ ⟨fun ha ↦ absurd ha (hmem i), fun hb ↦
      absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨y, hy⟩ : SB), ⟨i, hb⟩⟩) hynot⟩, hy.symm⟩

private lemma efWin_soundVG_of_rel (m : ℕ) : ∀ (k r : ℕ), k + r ≤ m →
    ∀ {a : Fin k → StarVertex} {b : Fin k → StarVertex'},
      (∀ i j : Fin k, a i = a j ↔ b i = b j) →
      (∀ i : Fin k, (blockShift m (blockOfA (a i)).1, (blockOfA (a i)).2) = blockOfB (b i)) →
      EFWin r soundVGInterpA a soundVGInterpB b
  | k, 0, _, a, b, heq, hcomp => by
    rw [efWin_zero, Interp.localIso_iff]
    refine ⟨heq, fun ⟨arity, rel, pos, args⟩ ↦ ?_⟩
    match arity, rel with
    | 2, () =>
      have hw : edgeByBlock (blockOfA (a (args 0))) (blockOfA (a (args 1))) =
          edgeByBlock (blockOfB (b (args 0))) (blockOfB (b (args 1))) := by
        rw [← hcomp (args 0), ← hcomp (args 1)]
        exact (edgeByBlock_congr (blockShift m) (blockShift m).injective _ _).symm
      change soundVGInterpA ⟨2, (), pos, a ∘ args⟩ = soundVGInterpB ⟨2, (), pos, b ∘ args⟩
      rw [soundVGInterpA_apply, soundVGInterpB_apply]
      dsimp only [Function.comp_apply]
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hw]
      · simp only [↓reduceIte, hw]
  | k, r + 1, hkr, a, b, heq, hcomp => by
    let gComp : (ℕ × ℕ) ≃ (Option ℕ × ℕ) := (blockShift m).prodCongr (Equiv.refl ℕ)
    have hgcomp (p : ℕ × ℕ) : gComp p = (blockShift m p.1, p.2) := rfl
    have hloc : Interp.LocalIso soundVGInterpA a soundVGInterpB b :=
      (efWin_zero _ _ _ _).mp (efWin_soundVG_of_rel m k 0 (by omega) heq hcomp)
    rw [efWin_succ]
    refine ⟨hloc, fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, heq', hxy⟩ := exists_fresh_of_block_match blockOfA blockOfB gComp a b heq
        (fun i ↦ (hgcomp _).symm ▸ hcomp i) (by omega) x
        (fiberAEquiv (blockOfA x)) (fiberBEquiv (gComp (blockOfA x)))
        (block_card_match m (blockOfA x))
      refine ⟨y, efWin_soundVG_of_rel m (k + 1) r (by omega) heq' fun i ↦ ?_⟩
      cases i using Fin.lastCases
      · simpa [hgcomp] using hxy
      · simp [hcomp]
    · have hc := block_card_match m (gComp.symm (blockOfB y))
      have hcard : blockCardB (blockOfB y) = blockCardA (gComp.symm (blockOfB y)) ∨
          (m ≤ blockCardB (blockOfB y) ∧ m ≤ blockCardA (gComp.symm (blockOfB y))) := by
        have h' : (blockShift m (gComp.symm (blockOfB y)).1, (gComp.symm (blockOfB y)).2) =
            blockOfB y := by
          rw [← hgcomp, Equiv.apply_symm_apply]
        rw [h'] at hc
        exact hc.imp Eq.symm And.symm
      obtain ⟨x, heq', hyx⟩ := exists_fresh_of_block_match blockOfB blockOfA gComp.symm b a
        (fun i j ↦ (heq i j).symm)
        (fun i ↦ gComp.symm_apply_eq.mpr ((hcomp i).symm.trans (hgcomp _).symm))
        (by omega) y (fiberBEquiv (blockOfB y)) (fiberAEquiv (gComp.symm (blockOfB y))) hcard
      refine ⟨x, efWin_soundVG_of_rel m (k + 1) r (by omega) (fun i j ↦ (heq' i j).symm) fun i ↦ ?_⟩
      cases i using Fin.lastCases
      · simpa [hgcomp] using (gComp.symm_apply_eq.mp hyx).symm
      · simp [hcomp]

theorem efUnrestrictedWin_soundVG_trop :
    EFUnrestrictedWin soundVGInterpA Fin.elim0 soundVGInterpB Fin.elim0 :=
  efUnrestrictedWin_iff.mpr fun m ↦
    efWin_soundVG_of_rel m 0 m (by omega) (fun i ↦ i.elim0) (fun i ↦ i.elim0)

theorem efUnrestrictedWin_soundVG_doubt :
    EFUnrestrictedWin soundVGDoubtInterpA Fin.elim0 soundVGDoubtInterpB Fin.elim0 :=
  efUnrestrictedWin_iff.mpr fun m ↦
    efWin_mapVal tropToDoubtInfHom ((efUnrestrictedWin_iff.mp efUnrestrictedWin_soundVG_trop) m)

private lemma starVertex_nonempty : Nonempty StarVertex := ⟨.center 0⟩
private lemma starVertex'_nonempty : Nonempty StarVertex' := ⟨.omegaCenter⟩

/-- **Theorem (`thm-soundVG`) on `𝕋`**: `G` is not sound for `≡` on `TropSemiring`. -/
theorem not_gSound_tropSemiring : ¬ GSound TropSemiring := fun hs ↦
  let _ := starVertex_nonempty
  let _ := starVertex'_nonempty
  not_elemEquiv_soundVG_trop.2 (hs soundVGInterpA soundVGInterpB
    soundVGInterpA_isModelDefining soundVGInterpB_isModelDefining efUnrestrictedWin_soundVG_trop)

/-- **Theorem (`thm-soundVG`) on `𝔻`**: `G` is not sound for `≡` on `DoubtSemiring`. -/
theorem not_gSound_doubtSemiring : ¬ GSound DoubtSemiring := fun hs ↦
  let _ := starVertex_nonempty
  let _ := starVertex'_nonempty
  not_elemEquiv_soundVG_doubt.2 (hs soundVGDoubtInterpA soundVGDoubtInterpB
    soundVGDoubtInterpA_isModelDefining soundVGDoubtInterpB_isModelDefining
    efUnrestrictedWin_soundVG_doubt)

/-- **Theorem (`thm-soundVG`) on `𝕍`**: `G` is not sound for `≡` on `ViterbiSemiring`. -/
theorem not_gSound_viterbiSemiring : ¬ GSound ViterbiSemiring :=
  not_gSound_of_infinitaryEquiv viterbiTropEquiv not_gSound_tropSemiring

/-- **Theorem (`thm-soundVG`) on `𝕃`**: `G` is not sound for `≡` on `LukasiewiczSemiring`. -/
theorem not_gSound_lukasiewiczSemiring : ¬ GSound LukasiewiczSemiring :=
  not_gSound_of_infinitaryEquiv lukasiewiczDoubtEquiv not_gSound_doubtSemiring

end SoundVG

end Papers.arxiv_2308_04910
