module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Fractional colorings of
   partial t-trees with no large clique", arXiv:2302.09028, https://arxiv.org/abs/2302.09028,
   DOI: https://doi.org/10.1016/j.disc.2025.114495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_09028/README.md.
-/

public import Papers.arxiv_2302_09028.UniversalTree

/-!
# Equivalence of Fractional Coloring and the Online Coloring Game (`arXiv:2302.09028`)

This module formalizes Bradshaw's reduction from arbitrary $K_{\omega+1}$-free partial $t$-trees
to the online coloring game, measure-preserving color-set transport, and the full equivalence
between bounded fractional chromatic number and Alice's winning strategies in
Peter Bradshaw, *Fractional colorings of partial $t$-trees with no large clique*
(`Fractional.tex`, `arXiv:2302.09028`).

## Main declarations

- `Papers.arxiv_2302_09028.fractionalChromaticNumber_le_of_aliceHasWinningStrategy`
- `Papers.arxiv_2302_09028.onlineGame_equiv`
- `Papers.arxiv_2302_09028.onlineGame_equiv_fixedColorSet`
- `Papers.arxiv_2302_09028.onlineGame_equiv_nat`
- `Papers.arxiv_2302_09028.onlineGame_equiv_type`
- `Papers.arxiv_2302_09028.onlineGame_equiv_exists_colorSet`
- `Papers.arxiv_2302_09028.exists_winning_and_not_winning_onlineGame

## Source correspondence

Corresponds to `\label{lem:game}` in `Fractional.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09028

open MeasureTheory

section BradshawReduction

private def bradshawH (t m : ℕ) (H₁ : SimpleGraph (Fin (t + m))) :
    SimpleGraph (Fin (t + (t + m))) where
  Adj x y :=
    if hx : x.1 < t then if hy : y.1 < t then x ≠ y else y.1 - t ≤ x.1
    else if hy : y.1 < t then x.1 - t ≤ y.1
    else H₁.Adj ⟨x.1 - t, by omega⟩ ⟨y.1 - t, by omega⟩
  symm := ⟨fun x y h ↦ by
    by_cases hx : x.1 < t <;> by_cases hy : y.1 < t <;> simp only [hx, hy, ↓reduceDIte] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    by_cases hx : x.1 < t <;> simp only [hx, ↓reduceDIte] at h
    · exact h rfl
    · exact H₁.loopless.irrefl _ h⟩

private lemma bradshawH_adj_lt_lt {t m : ℕ} {H₁ : SimpleGraph (Fin (t + m))}
    {x y : Fin (t + (t + m))} (hx : x.1 < t) (hy : y.1 < t) :
    (bradshawH t m H₁).Adj x y ↔ x ≠ y := by
  change (if hx' : x.1 < t then if hy' : y.1 < t then x ≠ y else _ else _) ↔ _
  simp [hx, hy]

private lemma bradshawH_adj_lt_ge {t m : ℕ} {H₁ : SimpleGraph (Fin (t + m))}
    {x y : Fin (t + (t + m))} (hx : x.1 < t) (hy : t ≤ y.1) :
    (bradshawH t m H₁).Adj x y ↔ y.1 - t ≤ x.1 := by
  have hy' : ¬ y.1 < t := by omega
  change (if hx' : x.1 < t then if hy' : y.1 < t then _ else y.1 - t ≤ x.1 else _) ↔ _
  simp [hx, hy']

private lemma bradshawH_adj_ge_lt {t m : ℕ} {H₁ : SimpleGraph (Fin (t + m))}
    {x y : Fin (t + (t + m))} (hx : t ≤ x.1) (hy : y.1 < t) :
    (bradshawH t m H₁).Adj x y ↔ x.1 - t ≤ y.1 := by
  have hx' : ¬ x.1 < t := by omega
  change (if hx' : x.1 < t then _ else if hy' : y.1 < t then x.1 - t ≤ y.1 else _) ↔ _
  simp [hx', hy]

private lemma bradshawH_adj_ge_ge {t m : ℕ} {H₁ : SimpleGraph (Fin (t + m))}
    {x y : Fin (t + (t + m))} (hx : t ≤ x.1) (hy : t ≤ y.1) :
    (bradshawH t m H₁).Adj x y ↔
      H₁.Adj ⟨x.1 - t, by omega⟩ ⟨y.1 - t, by omega⟩ := by
  have hx' : ¬ x.1 < t := by omega
  have hy' : ¬ y.1 < t := by omega
  change (if hx' : x.1 < t then _ else if hy' : y.1 < t then _ else
    H₁.Adj ⟨x.1 - t, _⟩ ⟨y.1 - t, _⟩) ↔ _
  simp [hx', hy']

private def bradshawB (t m : ℕ) (G₁ : SimpleGraph (Fin (t + m))) :
    SimpleGraph (Fin (t + (t + m))) where
  Adj x y :=
    if hx : t ≤ x.1 then
      if hy : t ≤ y.1 then G₁.Adj ⟨x.1 - t, by omega⟩ ⟨y.1 - t, by omega⟩ else False
    else False
  symm := ⟨fun x y h ↦ by
    by_cases hx : t ≤ x.1 <;> by_cases hy : t ≤ y.1 <;> simp only [hx, hy, ↓reduceDIte] at h ⊢
    exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    by_cases hx : t ≤ x.1 <;> simp only [hx, ↓reduceDIte] at h
    exact G₁.loopless.irrefl _ h⟩

private lemma bradshawB_adj_iff {t m : ℕ} {G₁ : SimpleGraph (Fin (t + m))}
    {x y : Fin (t + (t + m))} :
    (bradshawB t m G₁).Adj x y ↔
      ∃ (hx : t ≤ x.1) (hy : t ≤ y.1),
        G₁.Adj ⟨x.1 - t, by omega⟩ ⟨y.1 - t, by omega⟩ := by
  change (if hx : t ≤ x.1 then if hy : t ≤ y.1 then
    G₁.Adj ⟨x.1 - t, _⟩ ⟨y.1 - t, _⟩ else False else False) ↔ _
  by_cases hx : t ≤ x.1 <;> by_cases hy : t ≤ y.1 <;> simp [hx, hy]

private lemma bradshawB_le_bradshawH {t m : ℕ} {H₁ G₁ : SimpleGraph (Fin (t + m))}
    (hle : G₁ ≤ H₁) : bradshawB t m G₁ ≤ bradshawH t m H₁ := by
  intro x y hadj
  obtain ⟨hx, hy, hadj'⟩ := bradshawB_adj_iff.mp hadj
  exact (bradshawH_adj_ge_ge hx hy).mpr (hle hadj')

private lemma bradshawB_cliqueFree {t m ω : ℕ} {G₁ : SimpleGraph (Fin (t + m))}
    (hω : 2 ≤ ω) (hG : G₁.CliqueFree (ω + 1)) :
    (bradshawB t m G₁).CliqueFree (ω + 1) := by
  classical
  intro C hC
  have hge : ∀ x ∈ C, t ≤ x.1 := fun x hx ↦ by
    have hc := hC.card_eq
    have h2 : 1 < C.card := by omega
    obtain ⟨z, hz, hxz⟩ := Finset.exists_mem_ne h2 x
    exact (bradshawB_adj_iff.mp (hC.isClique hx hz hxz.symm)).1
  let e : Fin (t + m) ↪ Fin (t + (t + m)) := Fin.natAddEmb t
  let C₀ : Finset (Fin (t + m)) := C.preimage e e.injective.injOn
  have hC₀_map : C₀.map e = C := by
    ext x; simp only [Finset.mem_map, Finset.mem_preimage, C₀]
    refine ⟨fun ⟨k, hk, hx⟩ ↦ hx ▸ hk, fun hx ↦ ?_⟩
    have htx := hge x hx
    refine ⟨⟨x.1 - t, by omega⟩, ?_, Fin.ext (by simp [e]; omega)⟩
    convert hx using 1; exact Fin.ext (by simp [e]; omega)
  have hcard : C₀.card = ω + 1 := by
    have hc := hC.card_eq; rw [← hC₀_map, Finset.card_map] at hc; exact hc
  refine hG C₀ ⟨fun a ha b hb hne ↦ ?_, hcard⟩
  obtain ⟨_, _, hadj⟩ := bradshawB_adj_iff.mp
    (hC.isClique (hC₀_map ▸ Finset.mem_map_of_mem e ha)
      (hC₀_map ▸ Finset.mem_map_of_mem e hb) (e.injective.ne hne))
  convert hadj using 1 <;> exact Fin.ext (by simp [e])

private lemma attachFinCliqueGraph_comap_eq {n m : ℕ} (G : SimpleGraph (Fin m))
    (emb : Fin n ↪ Fin m) (emb1 : Fin (n + 1) ↪ Fin m) (vNew : Fin m) (S : Finset (Fin n))
    (hS : ∀ j : Fin n, j ∈ S ↔ G.Adj (emb j) vNew)
    (hcast : ∀ i : Fin n, emb1 i.castSucc = emb i) (hlast : emb1 (Fin.last n) = vNew) :
    attachFinCliqueGraph (G.comap emb) S = G.comap emb1 := by
  ext x y
  induction x using Fin.lastCases <;> induction y using Fin.lastCases
  · simp [SimpleGraph.irrefl]
  · rename_i y
    rw [attachFinCliqueGraph_adj_last_castSucc, hS y]
    simp only [SimpleGraph.comap_adj, hlast, hcast]; exact G.adj_comm _ _
  · rename_i x
    rw [attachFinCliqueGraph_adj_castSucc_last, hS x]
    simp only [SimpleGraph.comap_adj, hlast, hcast]
  · rename_i x y
    rw [attachFinCliqueGraph_adj_castSucc_castSucc]
    simp only [SimpleGraph.comap_adj, hcast]

private lemma play_bradshaw_loop {t m ω : ℕ} {C : Set ℝ}
    {H₁ G₁ : SimpleGraph (Fin (t + m))}
    (hinit : ∀ ⦃i j : Fin (t + m)⦄, i.1 < t → j.1 < t → i ≠ j → H₁.Adj i j)
    (hback : ∀ (k : Fin m), ∃ S : Finset (Fin (t + m)),
      (∀ j ∈ S, j.1 < t + k.1) ∧ S.card = t ∧
      (∀ j : Fin (t + m), j.1 < t + k.1 → (H₁.Adj j ⟨t + k.1, by omega⟩ ↔ j ∈ S)) ∧
      H₁.IsNClique t S)
    (hGH : G₁ ≤ H₁) (hBcf : (bradshawB t m G₁).CliqueFree (ω + 1)) :
    ∀ (rem r : ℕ) (hr : r + rem = t + m) (φ : Fin (t + r) → Set ℝ),
      IsValidGamePosition t ω r C
        ((bradshawH t m H₁).comap (Fin.castLEEmb (by omega : t + r ≤ t + (t + m))))
        ((bradshawB t m G₁).comap (Fin.castLEEmb (by omega : t + r ≤ t + (t + m)))) φ →
      AliceWinsFrom t ω C r rem
        ((bradshawH t m H₁).comap (Fin.castLEEmb (by omega : t + r ≤ t + (t + m))))
        ((bradshawB t m G₁).comap (Fin.castLEEmb (by omega : t + r ≤ t + (t + m)))) φ →
      ∃ ψ : Fin (t + (t + m)) → Set ℝ,
        (∀ u, MeasurableSet (ψ u) ∧ volume (ψ u) = 1 ∧ ψ u ⊆ C) ∧
        ∀ ⦃u v⦄, (bradshawB t m G₁).Adj u v → Disjoint (ψ u) (ψ v) := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro r hr φ hpos _
    obtain rfl : r = t + m := by omega
    exact ⟨φ, fun u ↦ ⟨hpos.measurableSet u, hpos.volume_eq_one u, hpos.subset u⟩,
      fun u v hadj ↦ hpos.disjoint_of_adj hadj⟩
  | succ rem ih =>
    intro r hr φ hpos hwin
    have hr_le : t + r ≤ t + (t + m) := by omega
    have hr1_le : t + (r + 1) ≤ t + (t + m) := by omega
    let emb : Fin (t + r) ↪ Fin (t + (t + m)) := Fin.castLEEmb hr_le
    let emb1 : Fin (t + (r + 1)) ↪ Fin (t + (t + m)) := Fin.castLEEmb hr1_le
    let Hr := (bradshawH t m H₁).comap emb
    let Br := (bradshawB t m G₁).comap emb
    let Hr1 := (bradshawH t m H₁).comap emb1
    let Br1 := (bradshawB t m G₁).comap emb1
    let vNew : Fin (t + (t + m)) := ⟨t + r, by omega⟩
    let K : Finset (Fin (t + r)) :=
      Finset.univ.filter fun j ↦ (bradshawH t m H₁).Adj (emb j) vNew
    let S : Finset (Fin (t + r)) :=
      Finset.univ.filter fun j ↦ (bradshawB t m G₁).Adj (emb j) vNew
    have hK_cl : Hr.IsNClique t K := by
      by_cases hrt : r < t
      · have hK_eq : K = Finset.univ.filter fun j : Fin (t + r) ↦ r ≤ j.1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, K]
          have hemb : (emb j).1 = j.1 := Fin.val_castLE hr_le j
          by_cases hjt : j.1 < t
          · rw [bradshawH_adj_lt_ge (by omega) (by dsimp [vNew]; omega)]
            dsimp [vNew]; rw [hemb]; omega
          · rw [bradshawH_adj_ge_ge (by omega) (by dsimp [vNew]; omega)]
            have hne : (⟨(emb j).1 - t, by omega⟩ : Fin (t + m)) ≠ ⟨vNew.1 - t, by omega⟩ :=
              Fin.ne_of_val_ne (by dsimp [vNew]; omega)
            have hadj := hinit (by dsimp; omega) (by dsimp [vNew]; omega) hne
            exact ⟨fun _ ↦ by omega, fun _ ↦ hadj⟩
        refine ⟨fun a ha b hb hne ↦ ?_, ?_⟩
        · rw [hK_eq, Finset.mem_coe, Finset.mem_filter] at ha hb
          have ha_val : (emb a).1 = a.1 := Fin.val_castLE hr_le a
          have hb_val : (emb b).1 = b.1 := Fin.val_castLE hr_le b
          change (bradshawH t m H₁).Adj (emb a) (emb b)
          by_cases hat : a.1 < t <;> by_cases hbt : b.1 < t
          · exact (bradshawH_adj_lt_lt (by omega) (by omega)).mpr (emb.injective.ne hne)
          · exact (bradshawH_adj_lt_ge (by omega) (by omega)).mpr (by have := hb.2; omega)
          · exact (bradshawH_adj_ge_lt (by omega) (by omega)).mpr (by have := ha.2; omega)
          · refine (bradshawH_adj_ge_ge (by omega) (by omega)).mpr
              (hinit (by dsimp; omega) (by dsimp; omega) (Fin.ne_of_val_ne ?_))
            intro heq; apply hne; exact Fin.ext (by dsimp at heq; omega)
        · rw [hK_eq]
          let g : Fin t ↪ Fin (t + r) :=
            ⟨fun x ↦ ⟨r + x.1, by omega⟩, fun a b h ↦ Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)⟩
          have hg (x : Fin t) : (g x).1 = r + x.1 := rfl
          have himg : (Finset.univ : Finset (Fin t)).map g =
              Finset.univ.filter fun j : Fin (t + r) ↦ r ≤ j.1 := by
            ext j; simp only [Finset.mem_map, Finset.mem_univ, Finset.mem_filter, true_and]
            refine ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, hg]; omega,
              fun hj ↦ ⟨⟨j.1 - r, by omega⟩, Fin.ext (by rw [hg]; dsimp; omega)⟩⟩
          rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      · have htr : t ≤ r := by omega
        let k : Fin m := ⟨r - t, by omega⟩
        obtain ⟨Sk, hSk_lt, hSk_card, hSk_adj, hSk_cl⟩ := hback k
        have hK_mem : ∀ j : Fin (t + r),
            j ∈ K ↔ ∃ hj : t ≤ j.1, (⟨j.1 - t, by omega⟩ : Fin (t + m)) ∈ Sk := by
          intro j; simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
          have hemb : (emb j).1 = j.1 := Fin.val_castLE hr_le j
          by_cases hjt : j.1 < t
          · rw [bradshawH_adj_lt_ge (by omega) (by dsimp [vNew]; omega)]
            have hnot : ¬ (vNew.1 - t ≤ (emb j).1) := by dsimp [vNew]; omega
            simp [hnot, show ¬ (t ≤ j.1) by omega]
          · rw [bradshawH_adj_ge_ge (by omega) (by dsimp [vNew]; omega)]
            have h1 : (⟨(emb j).1 - t, by omega⟩ : Fin (t + m)) = ⟨j.1 - t, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have h2 : (⟨vNew.1 - t, by omega⟩ : Fin (t + m)) = ⟨t + k.1, by omega⟩ :=
              Fin.ext (by dsimp [vNew, k]; omega)
            rw [h1, h2, hSk_adj _ (by dsimp [k]; omega)]
            exact ⟨fun h ↦ ⟨by omega, h⟩, fun ⟨_, h⟩ ↦ h⟩
        refine ⟨fun a ha b hb hne ↦ ?_, ?_⟩
        · obtain ⟨ha_t, ha_Sk⟩ := (hK_mem a).mp ha
          obtain ⟨hb_t, hb_Sk⟩ := (hK_mem b).mp hb
          have ha_val : (emb a).1 = a.1 := Fin.val_castLE hr_le a
          have hb_val : (emb b).1 = b.1 := Fin.val_castLE hr_le b
          change (bradshawH t m H₁).Adj (emb a) (emb b)
          rw [bradshawH_adj_ge_ge (by omega) (by omega)]
          have hcl := hSk_cl.isClique ha_Sk hb_Sk (Fin.ne_of_val_ne (by
            dsimp; intro heq; apply hne; exact Fin.ext (by omega)))
          convert hcl using 1 <;> exact Fin.ext (by dsimp; omega)
        · have hcard_eq : K.card = Sk.card := by
            refine Finset.card_bij (fun j _ ↦ ⟨j.1 - t, by omega⟩) (fun j hj ↦ ((hK_mem j).mp hj).2)
              (fun a ha b hb heq ↦ ?_) (fun u hu ↦ ?_)
            · obtain ⟨_, _⟩ := (hK_mem a).mp ha; obtain ⟨_, _⟩ := (hK_mem b).mp hb
              exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
            · have hu_lt : u.1 < r := by have := hSk_lt u hu; dsimp [k] at this; omega
              exact ⟨⟨t + u.1, by omega⟩, (hK_mem _).mpr ⟨by simp, by simpa using hu⟩,
                Fin.ext (by simp)⟩
          exact hcard_eq.trans hSk_card
    have hSK : S ⊆ K := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, K] at hj ⊢
      exact (bradshawB_le_bradshawH hGH) hj
    have hH_eq : attachFinCliqueGraph Hr K = Hr1 := attachFinCliqueGraph_comap_eq
      (bradshawH t m H₁) emb emb1 vNew K (fun j ↦ by simp [K]) (fun _ ↦ Fin.ext rfl) (Fin.ext rfl)
    have hB_eq : attachFinCliqueGraph Br S = Br1 := attachFinCliqueGraph_comap_eq
      (bradshawB t m G₁) emb emb1 vNew S (fun j ↦ by simp [S]) (fun _ ↦ Fin.ext rfl) (Fin.ext rfl)
    have hBr1_cf : (attachFinCliqueGraph Br S).CliqueFree (ω + 1) := by
      rw [hB_eq]
      exact hBcf.comap ⟨{ toFun := emb1, map_rel' := fun h ↦ h }, emb1.injective⟩
    have hbob : IsLegalBobMove t ω Hr Br K S :=
      (isLegalBobMove_iff _ _ _ _ _ _).mpr ⟨hK_cl, hSK, hBr1_cf⟩
    obtain ⟨A, halice, hnext⟩ := (aliceWinsFrom_succ_iff t ω C r rem Hr Br φ).mp hwin K S hbob
    have hpos1 : IsValidGamePosition t ω (r + 1) C Hr1 Br1 (Fin.snoc φ A) := by
      rw [← hH_eq, ← hB_eq]; exact isValidGamePosition_attachFinCliqueGraph hpos hbob halice
    have hwin1 : AliceWinsFrom t ω C (r + 1) rem Hr1 Br1 (Fin.snoc φ A) := by
      simpa [hH_eq, hB_eq] using hnext
    exact ih (r + 1) (by omega) (Fin.snoc φ A) hpos1 hwin1

private lemma fractionalChromaticNumber_le_of_aliceHasWinningStrategy_aux
    {V : Type*} [Fintype V] {G : SimpleGraph V} {t ω : ℕ}
    (hω : 2 ≤ ω) (htw : G.treewidth ≤ t) (hcl : G.cliqueNum ≤ ω) (k : ℝ)
    (hstrat : ∀ N : ℕ, 1 ≤ N →
      ∃ C' : Set ℝ, volume C' ≠ ⊤ ∧ (volume C').toReal = k ∧
        AliceHasWinningStrategy t ω N C') :
    G.fractionalChromaticNumber ≤ k := by
  classical
  obtain ⟨n, H₀, hH₀, ⟨f_copy⟩⟩ := SimpleGraph.isPartialTTree_iff_treewidth_le.mpr htw
  obtain ⟨m, σ, hinit, hback⟩ := hH₀.exists_construction_ordering
  let H₁ : SimpleGraph (Fin (t + m)) := H₀.comap σ
  have hback' : ∀ (k : Fin m), ∃ S : Finset (Fin (t + m)),
      (∀ j ∈ S, j.1 < t + k.1) ∧ S.card = t ∧
      (∀ j : Fin (t + m), j.1 < t + k.1 → (H₁.Adj j ⟨t + k.1, by omega⟩ ↔ j ∈ S)) ∧
      H₁.IsNClique t S := fun k ↦ by
    obtain ⟨S, hS_lt, hS_card, hS_adj, hS_cl⟩ := hback k
    exact ⟨S, hS_lt, hS_card, fun j hj ↦ hS_adj j hj, ⟨fun a ha b hb hne ↦
      hS_cl.isClique (Finset.mem_map_of_mem _ ha) (Finset.mem_map_of_mem _ hb)
        (σ.injective.ne hne), hS_card⟩⟩
  let g : V ↪ Fin (t + m) := ⟨fun v ↦ σ.symm (f_copy v), fun a b hab ↦
    f_copy.injective (σ.symm.injective hab)⟩
  let G₁ : SimpleGraph (Fin (t + m)) := G.map g
  have hGH : G₁ ≤ H₁ := by
    intro x y hadj
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj g G x y).mp hadj
    change H₀.Adj (σ (σ.symm (f_copy u))) (σ (σ.symm (f_copy v)))
    rw [σ.apply_symm_apply, σ.apply_symm_apply]
    exact f_copy.toHom.map_adj huv
  have hG₁_cf : G₁.CliqueFree (ω + 1) := fun s hs ↦ by
    rw [SimpleGraph.isNClique_map_iff (by omega : 1 < ω + 1)] at hs
    obtain ⟨s₀, hs₀, _⟩ := hs
    have hle := hs₀.isClique.card_le_cliqueNum
    rw [hs₀.card_eq] at hle; omega
  obtain ⟨C', hC'_fin, hC'_vol, hstratN⟩ := hstrat (max (t + m) 1) (le_max_right _ _)
  obtain ⟨φ₀, hpos₀, hwin₀⟩ :=
    (aliceHasWinningStrategy_iff _ _ _ _).mp (hstratN.mono_turn (le_max_left (t + m) 1))
  have h0_le : t + 0 ≤ t + (t + m) := by omega
  have hH0 : (bradshawH t m H₁).comap (Fin.castLEEmb h0_le) = ⊤ := by
    ext x y; simp only [SimpleGraph.comap_adj, Fin.castLEEmb_apply, SimpleGraph.top_adj]
    rw [bradshawH_adj_lt_lt x.isLt y.isLt]; simp [Fin.ext_iff]
  have hB0 : (bradshawB t m G₁).comap (Fin.castLEEmb h0_le) = ⊥ := by
    ext x y
    simp only [SimpleGraph.comap_adj, Fin.castLEEmb_apply, SimpleGraph.bot_adj, iff_false]
    rw [bradshawB_adj_iff]; rintro ⟨hx, _⟩; exact absurd hx (not_le_of_gt x.isLt)
  have hpos0' : IsValidGamePosition t ω 0 C'
      ((bradshawH t m H₁).comap (Fin.castLEEmb h0_le))
      ((bradshawB t m G₁).comap (Fin.castLEEmb h0_le)) φ₀ := by rwa [hH0, hB0]
  have hwin0' : AliceWinsFrom t ω C' 0 (t + m)
      ((bradshawH t m H₁).comap (Fin.castLEEmb h0_le))
      ((bradshawB t m G₁).comap (Fin.castLEEmb h0_le)) φ₀ := by rwa [hH0, hB0]
  obtain ⟨ψ, hψ_meas, hψ_adj⟩ := play_bradshaw_loop (fun i j hi hj hij ↦ hinit hi hj hij)
    hback' hGH (bradshawB_cliqueFree hω hG₁_cf) (t + m) 0 (Nat.zero_add _) φ₀ hpos0' hwin0'
  let φG : V → Set ℝ := fun v ↦ ψ ⟨t + (g v).1, by omega⟩
  have hφG : G.IsMeasurableFractionalColoring φG := by
    refine ⟨fun v ↦ ⟨(hψ_meas _).1, (hψ_meas _).2.1⟩, fun u v huv ↦ hψ_adj ?_⟩
    rw [bradshawB_adj_iff]
    refine ⟨by simp, by simp, ?_⟩
    have hguv : G₁.Adj (g u) (g v) := (SimpleGraph.map_adj g G _ _).mpr ⟨u, v, huv, rfl, rfl⟩
    convert hguv using 1 <;> exact Fin.ext (by simp)
  exact (hφG.fractionalChromaticNumber_le.trans (ENNReal.toReal_mono hC'_fin
    (measure_mono (Set.iUnion_subset fun v ↦ (hψ_meas _).2.2)))).trans_eq hC'_vol

/-- **Game-to-graph reduction (`←` direction of `lem:game`)**: if Alice has a winning strategy in
the online coloring game for `K_{ω+1}`-free partial `t`-trees (`ω ≥ 2`) using a finite-measure
color set `C`, then every partial `t`-tree `G` with `G.cliqueNum ≤ ω` satisfies
`G.fractionalChromaticNumber ≤ (volume C).toReal`. -/
theorem fractionalChromaticNumber_le_of_aliceHasWinningStrategy
    {V : Type*} [Fintype V] {G : SimpleGraph V} {t ω : ℕ}
    (hω : 2 ≤ ω) (htw : G.treewidth ≤ t) (hcl : G.cliqueNum ≤ ω)
    {C : Set ℝ} (hC_fin : volume C ≠ ⊤)
    (hstrat : ∀ N : ℕ, 1 ≤ N → AliceHasWinningStrategy t ω N C) :
    G.fractionalChromaticNumber ≤ (volume C).toReal :=
  fractionalChromaticNumber_le_of_aliceHasWinningStrategy_aux hω htw hcl (volume C).toReal
    fun N hN ↦ ⟨C, hC_fin, rfl, hstrat N hN⟩

end BradshawReduction

section ColorSetTransport

private noncomputable def cumVol (C : Set ℝ) (r : ℝ) : ℝ :=
  (volume (C ∩ Set.Iic r)).toReal

private lemma cumVol_mono {C : Set ℝ} (hfin : volume C ≠ ⊤) : Monotone (cumVol C) := by
  intro r₁ r₂ hle
  have h2 : volume (C ∩ Set.Iic r₂) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt hfin.lt_top).ne
  exact ENNReal.toReal_mono h2
    (measure_mono (Set.inter_subset_inter_right C (Set.Iic_subset_Iic.mpr hle)))

private lemma cumVol_continuous {C : Set ℝ} (hfin : volume C ≠ ⊤) : Continuous (cumVol C) := by
  have hlip : ∀ x y : ℝ, x ≤ y → |cumVol C y - cumVol C x| ≤ |y - x| := fun x y hxy ↦ by
    have hx_ne : volume (C ∩ Set.Iic x) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt hfin.lt_top).ne
    have hcov : C ∩ Set.Iic y ⊆ (C ∩ Set.Iic x) ∪ Set.Ioc x y := fun z ⟨hzC, hzy⟩ ↦ by
      by_cases hzx : z ≤ x
      · exact Or.inl ⟨hzC, hzx⟩
      · exact Or.inr ⟨lt_of_not_ge hzx, hzy⟩
    have h_tr : cumVol C y ≤ cumVol C x + (y - x) := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx_ne, by simp [Real.volume_Ioc]⟩)
        ((measure_mono hcov).trans (measure_union_le _ _))
      rwa [ENNReal.toReal_add hx_ne (by simp [Real.volume_Ioc]), Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr (cumVol_mono hfin hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with hxy | hyx
  · exact (hlip x y hxy).trans_lt (by simpa [abs_sub_comm] using hy)
  · rw [abs_sub_comm]; exact (hlip y x hyx).trans_lt (by simpa [abs_sub_comm] using hy)

private lemma cumVol_tendsto_atTop {C : Set ℝ} (hfin : volume C ≠ ⊤) :
    Filter.Tendsto (cumVol C) Filter.atTop (nhds (volume C).toReal) := by
  have ht := MeasureTheory.tendsto_measure_Iic_atTop (volume.restrict C)
  rw [Measure.restrict_apply_univ C] at ht
  refine ((ENNReal.tendsto_toReal hfin).comp ht).congr fun r ↦ ?_
  simp [cumVol, Measure.restrict_apply measurableSet_Iic, Set.inter_comm]

private lemma cumVol_tendsto_atBot {C : Set ℝ} (hfin : volume C ≠ ⊤) :
    Filter.Tendsto (cumVol C) Filter.atBot (nhds 0) := by
  let s : ℕ → Set ℝ := fun n ↦ Set.Iic (-(n : ℝ))
  have hs_anti : Antitone s := fun a b hab ↦ Set.Iic_subset_Iic.mpr (by simp [hab])
  have hs_fin : (volume.restrict C) (s 0) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Iic]
    exact ((measure_mono Set.inter_subset_right).trans_lt hfin.lt_top).ne
  have hs_iInter : (⋂ n : ℕ, s n) = ∅ := by
    ext r; simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le, s]
    obtain ⟨n, hn⟩ := exists_nat_gt (-r); exact ⟨n, by linarith⟩
  have ht := MeasureTheory.tendsto_measure_iInter_atTop
    (fun n ↦ measurableSet_Iic.nullMeasurableSet) hs_anti ⟨0, hs_fin⟩
  rw [hs_iInter, measure_empty] at ht
  have hcomp := (ENNReal.tendsto_toReal (by simp)).comp ht
  simp only [ENNReal.toReal_zero] at hcomp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hcomp) ε hε)
  rw [Filter.eventually_atBot]
  refine ⟨-(N : ℝ), fun r hr ↦ ?_⟩
  have h0 : 0 ≤ cumVol C r := ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  have hFN : cumVol C (-(N : ℝ)) < ε := by
    have hN' := hN N le_rfl
    have heq : cumVol C (-(N : ℝ)) = ((volume.restrict C) (s N)).toReal := by
      simp [cumVol, s, Measure.restrict_apply measurableSet_Iic, Set.inter_comm]
    have h0N : 0 ≤ cumVol C (-(N : ℝ)) := ENNReal.toReal_nonneg
    change dist (((volume.restrict C) (s N)).toReal) 0 < ε at hN'
    rw [← heq, Real.dist_eq, sub_zero, abs_of_nonneg h0N] at hN'
    exact hN'
  exact (cumVol_mono hfin hr).trans_lt hFN

private lemma map_cumVol_restrict_eq {C : Set ℝ} (hfin : volume C ≠ ⊤) :
    (volume.restrict C).map (cumVol C) = volume.restrict (Set.Ioo 0 (volume C).toReal) := by
  let L := (volume C).toReal
  let μ := (volume.restrict C).map (cumVol C)
  let ν := volume.restrict (Set.Ioo 0 L)
  have hfin_rest : IsFiniteMeasure (volume.restrict C) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hfin.lt_top⟩
  have hfin_map : IsFiniteMeasure μ := Measure.isFiniteMeasure_map (volume.restrict C) (cumVol C)
  refine Measure.ext_of_Iic μ ν fun b ↦ ?_
  have hμ : μ (Set.Iic b) = volume (C ∩ {r : ℝ | cumVol C r ≤ b}) := by
    rw [Measure.map_apply (cumVol_continuous hfin).measurable measurableSet_Iic,
      Measure.restrict_apply ((cumVol_continuous hfin).measurable measurableSet_Iic),
      Set.inter_comm]; rfl
  have hν : ν (Set.Iic b) = volume (Set.Iic b ∩ Set.Ioo 0 L) :=
    Measure.restrict_apply measurableSet_Iic
  rw [hμ, hν]
  rcases le_or_gt b 0 with hb0 | hb0
  · have hI : Set.Iic b ∩ Set.Ioo 0 L = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo] at hx; linarith
    rw [hI, measure_empty]
    rcases lt_or_eq_of_le hb0 with hblt | rfl
    · have hemp : {r : ℝ | cumVol C r ≤ b} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
        have h0 : 0 ≤ cumVol C r := ENNReal.toReal_nonneg; change cumVol C r ≤ b at hr; linarith
      rw [hemp, Set.inter_empty, measure_empty]
    · let S := {r : ℝ | cumVol C r ≤ 0}
      change volume (C ∩ S) = 0
      have hS_closed : IsClosed S := isClosed_Iic.preimage (cumVol_continuous hfin)
      by_cases hne : S.Nonempty
      · by_cases hbdd : BddAbove S
        · let r₀ := sSup S
          have hr₀ : r₀ ∈ S := hS_closed.csSup_mem hne hbdd
          have hvol_r₀ : volume (C ∩ Set.Iic r₀) = 0 := by
            have h0 : cumVol C r₀ = 0 := le_antisymm hr₀ ENNReal.toReal_nonneg
            have hne_top : volume (C ∩ Set.Iic r₀) ≠ ⊤ :=
              ((measure_mono Set.inter_subset_left).trans_lt hfin.lt_top).ne
            rw [← ENNReal.ofReal_toReal hne_top]; change ENNReal.ofReal (cumVol C r₀) = 0; simp [h0]
          exact le_antisymm
            ((measure_mono (Set.inter_subset_inter_right C fun r hr ↦ le_csSup hbdd hr)).trans_eq
              hvol_r₀)
            zero_le
        · have hC0 : volume C = 0 := by
            have hstep : ∀ n : ℕ, volume (C ∩ Set.Iic (n : ℝ)) = 0 := fun n ↦ by
              rw [not_bddAbove_iff] at hbdd
              obtain ⟨r, hrS, hnr⟩ := hbdd (n : ℝ)
              have hFn : cumVol C (n : ℝ) = 0 :=
                le_antisymm ((cumVol_mono hfin hnr.le).trans hrS) ENNReal.toReal_nonneg
              have hne_top : volume (C ∩ Set.Iic (n : ℝ)) ≠ ⊤ :=
                ((measure_mono Set.inter_subset_left).trans_lt hfin.lt_top).ne
              rw [← ENNReal.ofReal_toReal hne_top]; change ENNReal.ofReal (cumVol C (n : ℝ)) = 0
              simp [hFn]
            have hcov : C = ⋃ n : ℕ, C ∩ Set.Iic (n : ℝ) := by
              ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic]
              exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
            rw [hcov]; exact measure_iUnion_null hstep
          exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq hC0) zero_le
      · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne, Set.inter_empty, measure_empty]
  · by_cases hbL : b < L
    · have hI : Set.Iic b ∩ Set.Ioo 0 L = Set.Ioc 0 b := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨hxb, hx0, _⟩ ↦ ⟨hx0, hxb⟩, fun ⟨hx0, hxb⟩ ↦ ⟨hxb, hx0, hxb.trans_lt hbL⟩⟩
      rw [hI, Real.volume_Ioc, sub_zero]
      let S := {r : ℝ | cumVol C r ≤ b}
      change volume (C ∩ S) = ENNReal.ofReal b
      have hS_closed : IsClosed S := isClosed_Iic.preimage (cumVol_continuous hfin)
      have hne : S.Nonempty :=
        let ⟨r₁, hr₁⟩ := ((cumVol_tendsto_atBot hfin).eventually (gt_mem_nhds hb0)).exists
        ⟨r₁, hr₁.le⟩
      have hbdd : BddAbove S := by
        obtain ⟨r₂, hr₂⟩ := ((cumVol_tendsto_atTop hfin).eventually (lt_mem_nhds hbL)).exists
        refine ⟨r₂, fun r hr ↦ ?_⟩
        by_contra hlt; push Not at hlt; change cumVol C r ≤ b at hr
        linarith [hr, hr₂, cumVol_mono hfin hlt.le]
      let r₀ := sSup S
      have hr₀_le : cumVol C r₀ ≤ b := hS_closed.csSup_mem hne hbdd
      have hr₀_ge : b ≤ cumVol C r₀ := by
        by_contra hlt; push Not at hlt
        obtain ⟨δ, hδ, hball⟩ :=
          Metric.continuous_iff.mp (cumVol_continuous hfin) r₀ (b - cumVol C r₀) (by linarith)
        have hr1 : r₀ + δ / 2 ∈ S := by
          have hdist : dist (r₀ + δ / 2) r₀ < δ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
          have hdist2 := hball (r₀ + δ / 2) hdist; rw [Real.dist_eq] at hdist2
          have := (le_abs_self _).trans_lt hdist2; change cumVol C (r₀ + δ / 2) ≤ b; linarith
        linarith [le_csSup hbdd hr1]
      have hS_eq : S = Set.Iic r₀ :=
        Set.ext fun r ↦ ⟨fun hr ↦ le_csSup hbdd hr, fun hr ↦ (cumVol_mono hfin hr).trans hr₀_le⟩
      have hne_top : volume (C ∩ Set.Iic r₀) ≠ ⊤ :=
        ((measure_mono Set.inter_subset_left).trans_lt hfin.lt_top).ne
      rw [hS_eq, ← ENNReal.ofReal_toReal hne_top]
      change ENNReal.ofReal (cumVol C r₀) = ENNReal.ofReal b; rw [le_antisymm hr₀_le hr₀_ge]
    · have hLb : L ≤ b := le_of_not_gt hbL
      have hI : Set.Iic b ∩ Set.Ioo 0 L = Set.Ioo 0 L :=
        Set.inter_eq_right.mpr fun _ ⟨_, hxL⟩ ↦ hxL.le.trans hLb
      rw [hI, Real.volume_Ioo, sub_zero]
      have hS_eq : {r : ℝ | cumVol C r ≤ b} = Set.univ :=
        Set.eq_univ_of_forall fun r ↦ (ENNReal.toReal_mono hfin
          (measure_mono Set.inter_subset_left)).trans hLb
      rw [hS_eq, Set.inter_univ, ENNReal.ofReal_toReal hfin]

private lemma volume_inter_preimage_eq {C₁ C₂ A : Set ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (hmap : (volume.restrict C₂).map f = volume.restrict C₁)
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ C₁) :
    volume (C₂ ∩ f ⁻¹' A) = volume A := by
  calc volume (C₂ ∩ f ⁻¹' A) = (volume.restrict C₂) (f ⁻¹' A) := by
        rw [Measure.restrict_apply (hf hA_meas), Set.inter_comm]
    _ = ((volume.restrict C₂).map f) A := (Measure.map_apply hf hA_meas).symm
    _ = (volume.restrict C₁) A := by rw [hmap]
    _ = volume (A ∩ C₁) := Measure.restrict_apply hA_meas
    _ = volume A := by rw [Set.inter_eq_left.mpr hA_sub]

private lemma aliceWinsFrom_pullback {t ω : ℕ} {C₁ C₂ : Set ℝ} {f : ℝ → ℝ}
    (hC₂ : MeasurableSet C₂) (hf : Measurable f)
    (hmap : (volume.restrict C₂).map f = volume.restrict C₁) :
    ∀ (i rem : ℕ) (H B : SimpleGraph (Fin (t + i))) (φ : Fin (t + i) → Set ℝ),
      AliceWinsFrom t ω C₁ i rem H B φ →
      AliceWinsFrom t ω C₂ i rem H B (fun u ↦ C₂ ∩ f ⁻¹' (φ u)) := by
  intro i rem
  induction rem generalizing i with
  | zero => intro H B φ _; simp
  | succ rem ih =>
    intro H B φ hwin
    rw [aliceWinsFrom_succ_iff] at hwin ⊢
    intro K S hbob
    obtain ⟨A, halice, hnext⟩ := hwin K S hbob
    let A' : Set ℝ := C₂ ∩ f ⁻¹' A
    have hA' : IsLegalAliceResponse C₂ (fun u ↦ C₂ ∩ f ⁻¹' (φ u)) S A' :=
      (isLegalAliceResponse_iff _ _ _ _).mpr ⟨hC₂.inter (hf halice.measurableSet),
        (volume_inter_preimage_eq hf hmap halice.measurableSet halice.subset).trans
          halice.volume_eq_one,
        Set.inter_subset_left, fun u hu ↦
          ((halice.disjoint_of_mem hu).preimage f).mono
            Set.inter_subset_right Set.inter_subset_right⟩
    have hsnoc : Fin.snoc (α := fun _ ↦ Set ℝ) (fun u ↦ C₂ ∩ f ⁻¹' (φ u)) A' =
        fun u ↦ C₂ ∩ f ⁻¹' (Fin.snoc (α := fun _ ↦ Set ℝ) φ A u) := by
      funext u; induction u using Fin.lastCases <;> simp [A', Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨A', hA', ?_⟩
    rw [hsnoc]
    exact ih (i + 1) (attachFinCliqueGraph H K) (attachFinCliqueGraph B S) (Fin.snoc φ A) hnext

private lemma aliceHasWinningStrategy_of_map_restrict_eq {t ω N : ℕ} {C₁ C₂ : Set ℝ}
    {f : ℝ → ℝ} (hC₂ : MeasurableSet C₂) (hf : Measurable f)
    (hmap : (volume.restrict C₂).map f = volume.restrict C₁)
    (h : AliceHasWinningStrategy t ω N C₁) :
    AliceHasWinningStrategy t ω N C₂ := by
  obtain ⟨φ₀, hpos, hwin⟩ := (aliceHasWinningStrategy_iff _ _ _ _).mp h
  refine (aliceHasWinningStrategy_iff _ _ _ _).mpr
    ⟨fun u ↦ C₂ ∩ f ⁻¹' (φ₀ u), (isValidGamePosition_iff _ _ _ _ _ _ _).mpr ⟨hpos.isTTree, hpos.le,
      hpos.cliqueFree, fun u ↦ ⟨hC₂.inter (hf (hpos.measurableSet u)),
        (volume_inter_preimage_eq hf hmap (hpos.measurableSet u) (hpos.subset u)).trans
          (hpos.volume_eq_one u),
        Set.inter_subset_left⟩,
      fun _ _ hadj ↦ ((hpos.disjoint_of_adj hadj).preimage f).mono
        Set.inter_subset_right Set.inter_subset_right⟩,
      aliceWinsFrom_pullback hC₂ hf hmap 0 N ⊤ ⊥ φ₀ hwin⟩

end ColorSetTransport

section GameEquiv

private lemma universalBlueGraph_bound_of_treewidth_eq {t ω N : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω)
    {k : ℝ}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.treewidth = t → G.cliqueNum ≤ ω → G.fractionalChromaticNumber ≤ k) :
    ∃ (n : ℕ) (B : SimpleGraph (Fin n)),
      B.IsPartialTTree t ∧ B.CliqueFree (ω + 1) ∧ B.fractionalChromaticNumber ≤ k ∧
        (∀ k' : ℝ, B.fractionalChromaticNumber ≤ k' →
          AliceHasWinningStrategy t ω N (Set.Ioo 0 k')) := by
  obtain ⟨n, B, hB_pt, hB_cf, hB_win⟩ := exists_universalBlueGraph t ω N (by omega)
  let Ktt := completeBipartiteGraph (Fin t) (Fin t)
  let G' := B ⊕g Ktt
  let e : Fin n ⊕ (Fin t ⊕ Fin t) ≃ Fin (n + (t + t)) :=
    (Fintype.equivFin _).trans (finCongr (by simp))
  let G : SimpleGraph (Fin (n + (t + t))) := G'.comap e.symm
  let iso : G' ≃g G := { toEquiv := e, map_rel_iff' := by simp [G] }
  have hB_tw : B.treewidth ≤ t := SimpleGraph.isPartialTTree_iff_treewidth_le.mp hB_pt
  have hG_tw : G.treewidth = t := by
    rw [← iso.treewidth_eq, SimpleGraph.treewidth_sum,
      SimpleGraph.treewidth_completeBipartiteGraph_fin, min_self]
    exact max_eq_right hB_tw
  have hne : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  have hKtt_cl : Ktt.cliqueNum = 2 := SimpleGraph.cliqueNum_completeBipartiteGraph
  have hB_cl : B.cliqueNum ≤ ω := cliqueNum_le_of_cliqueFree_succ hB_cf
  have hG_cl : G.cliqueNum ≤ ω := by
    rw [← SimpleGraph.cliqueNum_congr iso, SimpleGraph.cliqueNum_sum_eq_max_of_finite, hKtt_cl]
    exact max_le hB_cl hω
  have hG_frac : G.fractionalChromaticNumber ≤ k := h (n + (t + t)) G hG_tw hG_cl
  have hB_frac : B.fractionalChromaticNumber ≤ k := by
    rw [← iso.fractionalChromaticNumber_eq, SimpleGraph.fractionalChromaticNumber_sum] at hG_frac
    exact (le_max_left _ _).trans hG_frac
  exact ⟨n, B, hB_pt, hB_cf, hB_frac, hB_win⟩

/-- **Exact equivalence between bounded fractional chromatic number and the online coloring game**
(`lem:game`, generalized to arbitrary `k : ℝ` and `2 ≤ ω` without requiring `ω ≤ t`). -/
theorem onlineGame_equiv {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω) (k : ℝ) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.treewidth = t → G.cliqueNum ≤ ω → G.fractionalChromaticNumber ≤ k) ↔
      (∀ N : ℕ, 1 ≤ N → ∃ C : Set ℝ,
        MeasurableSet C ∧ volume C ≠ ⊤ ∧ (volume C).toReal = k ∧
          AliceHasWinningStrategy t ω N C) := by
  refine ⟨fun h N _ ↦ ?_, fun h n G htw hcl ↦ ?_⟩
  · obtain ⟨_, B, _, _, hB_frac, hB_win⟩ := universalBlueGraph_bound_of_treewidth_eq ht hω h
    have hk0 : 0 ≤ k := B.fractionalChromaticNumber_nonneg.trans hB_frac
    refine ⟨Set.Ioo 0 k, measurableSet_Ioo, ?_, ?_, hB_win k hB_frac⟩
    · simp [Real.volume_Ioo]
    · simp [Real.volume_Ioo, ENNReal.toReal_ofReal hk0]
  · refine fractionalChromaticNumber_le_of_aliceHasWinningStrategy_aux hω htw.le hcl k ?_
    intro N hN
    obtain ⟨C, _, hfin, heq, hstrat⟩ := h N hN
    exact ⟨C, hfin, heq, hstrat⟩

/-- Fixed-color-set form of `onlineGame_equiv`: every `K_{ω+1}`-free partial `t`-tree has
fractional chromatic number at most `(volume C).toReal` if and only if Alice has a winning strategy
in the online coloring game using the fixed measurable finite-measure color set `C`. -/
theorem onlineGame_equiv_fixedColorSet {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω)
    {C : Set ℝ} (hC_meas : MeasurableSet C) (hC_fin : volume C ≠ ⊤) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.treewidth = t → G.cliqueNum ≤ ω →
          G.fractionalChromaticNumber ≤ (volume C).toReal) ↔
      (∀ N : ℕ, 1 ≤ N → AliceHasWinningStrategy t ω N C) := by
  refine ⟨fun h N _ ↦ ?_, fun hstrat n G htw hcl ↦ ?_⟩
  · obtain ⟨_, _, _, _, hB_frac, hB_win⟩ := universalBlueGraph_bound_of_treewidth_eq ht hω h
    exact aliceHasWinningStrategy_of_map_restrict_eq hC_meas
      (cumVol_continuous hC_fin).measurable (map_cumVol_restrict_eq hC_fin)
      (hB_win (volume C).toReal hB_frac)
  · exact fractionalChromaticNumber_le_of_aliceHasWinningStrategy hω htw.le hcl hC_fin hstrat

/-- Integer-valued form of `onlineGame_equiv` (`lem:game` for `k : ℕ`). -/
theorem onlineGame_equiv_nat {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω) (k : ℕ) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.treewidth = t → G.cliqueNum ≤ ω → G.fractionalChromaticNumber ≤ (k : ℝ)) ↔
      (∀ N : ℕ, 1 ≤ N → ∃ C : Set ℝ,
        MeasurableSet C ∧ volume C ≠ ⊤ ∧ (volume C).toReal = (k : ℝ) ∧
          AliceHasWinningStrategy t ω N C) :=
  onlineGame_equiv ht hω (k : ℝ)

/-- Arbitrary-universe finite-graph form of `onlineGame_equiv`. -/
theorem onlineGame_equiv_type.{u} {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω) (k : ℝ) :
    (∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        G.treewidth = t → G.cliqueNum ≤ ω → G.fractionalChromaticNumber ≤ k) ↔
      (∀ N : ℕ, 1 ≤ N → ∃ C : Set ℝ,
        MeasurableSet C ∧ volume C ≠ ⊤ ∧ (volume C).toReal = k ∧
          AliceHasWinningStrategy t ω N C) := by
  rw [← onlineGame_equiv ht hω k]
  refine ⟨fun h n G htw hcl ↦ ?_, fun h V _ G htw hcl ↦ ?_⟩
  · let G_u : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift
    let iso_u : G_u ≃g G := { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }
    rw [← iso_u.fractionalChromaticNumber_eq]
    exact h G_u (by rwa [iso_u.treewidth_eq]) (by rwa [SimpleGraph.cliqueNum_congr iso_u])
  · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := by simp [G'] }
    rw [iso.fractionalChromaticNumber_eq]
    exact h (Fintype.card V) G' (by rwa [← iso.treewidth_eq])
      (by rwa [← SimpleGraph.cliqueNum_congr iso])

/-- Existential-color-set form of `onlineGame_equiv`: every `K_{ω+1}`-free partial `t`-tree has
fractional chromatic number at most `k` if and only if there exists a single measurable color set
`C` of finite measure `k` admitting an Alice winning strategy for every turn horizon `N ≥ 1`. -/
theorem onlineGame_equiv_exists_colorSet {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω) (k : ℝ) :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.treewidth = t → G.cliqueNum ≤ ω → G.fractionalChromaticNumber ≤ k) ↔
      ∃ C : Set ℝ, MeasurableSet C ∧ volume C ≠ ⊤ ∧ (volume C).toReal = k ∧
        ∀ N : ℕ, 1 ≤ N → AliceHasWinningStrategy t ω N C := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC_meas, hC_fin, hC_vol, hstrat⟩ ↦
    (onlineGame_equiv ht hω k).mpr fun N hN ↦ ⟨C, hC_meas, hC_fin, hC_vol, hstrat N hN⟩⟩
  obtain ⟨_, B, _, _, hB_frac, _⟩ := universalBlueGraph_bound_of_treewidth_eq (N := 1) ht hω h
  have hk0 : 0 ≤ k := B.fractionalChromaticNumber_nonneg.trans hB_frac
  have hC_fin : volume (Set.Ioo (0 : ℝ) k) ≠ ⊤ := by simp [Real.volume_Ioo]
  have hC_vol : (volume (Set.Ioo (0 : ℝ) k)).toReal = k := by
    simp [Real.volume_Ioo, ENNReal.toReal_ofReal hk0]
  refine ⟨Set.Ioo 0 k, measurableSet_Ioo, hC_fin, hC_vol,
    (onlineGame_equiv_fixedColorSet ht hω measurableSet_Ioo hC_fin).mp ?_⟩
  intro n G htw hcl
  exact (h n G htw hcl).trans_eq hC_vol.symm

/-- Unconditional non-vacuity and non-triviality witness for the online coloring game: for
`(t, ω) = (2, 2)`, Alice has a winning strategy for every horizon `N ≥ 1` using `(0, 3)`, whereas
`K_{2,2}` witnesses that Alice has no winning strategy for all `N ≥ 1` using `(0, 3 / 2)`. -/
theorem exists_winning_and_not_winning_onlineGame :
    (∀ N : ℕ, 1 ≤ N → AliceHasWinningStrategy 2 2 N (Set.Ioo (0 : ℝ) 3)) ∧
      ¬ (∀ N : ℕ, 1 ≤ N → AliceHasWinningStrategy 2 2 N (Set.Ioo (0 : ℝ) (3 / 2))) := by
  refine ⟨?_, fun hstrat ↦ ?_⟩
  · have hC_fin : volume (Set.Ioo (0 : ℝ) 3) ≠ ⊤ := by simp [Real.volume_Ioo]
    have hC_vol : (volume (Set.Ioo (0 : ℝ) 3)).toReal = 3 := by simp [Real.volume_Ioo]
    refine (onlineGame_equiv_fixedColorSet (by omega) (by omega) measurableSet_Ioo hC_fin).mp
      fun n G htw _ ↦ ?_
    have hle := G.fractionalChromaticNumber_le_natCast_of_colorable
      (htw ▸ G.colorable_treewidth_add_one)
    exact hle.trans_eq (by norm_num [hC_vol])
  · have hC_fin : volume (Set.Ioo (0 : ℝ) (3 / 2)) ≠ ⊤ := by simp [Real.volume_Ioo]
    have hC_vol : (volume (Set.Ioo (0 : ℝ) (3 / 2))).toReal = 3 / 2 := by
      simp [Real.volume_Ioo]; norm_num
    have hbound :=
      (onlineGame_equiv_fixedColorSet (by omega) (by omega) measurableSet_Ioo hC_fin).mpr hstrat
    let K22 := completeBipartiteGraph (Fin 2) (Fin 2)
    let e : Fin 2 ⊕ Fin 2 ≃ Fin (2 + 2) := finSumFinEquiv
    let G : SimpleGraph (Fin (2 + 2)) := K22.comap e.symm
    let iso : K22 ≃g G := { toEquiv := e, map_rel_iff' := by simp [G] }
    have htw : G.treewidth = 2 := by
      rw [← iso.treewidth_eq, SimpleGraph.treewidth_completeBipartiteGraph_fin, min_self]
    have hcl : G.cliqueNum ≤ 2 := by
      rw [← SimpleGraph.cliqueNum_congr iso, SimpleGraph.cliqueNum_completeBipartiteGraph]
    have hfrac : G.fractionalChromaticNumber = 2 := by
      rw [← iso.fractionalChromaticNumber_eq,
        SimpleGraph.fractionalChromaticNumber_completeBipartiteGraph]
    have hle := hbound (2 + 2) G htw hcl
    linarith

end GameEquiv

end Papers.arxiv_2302_09028
