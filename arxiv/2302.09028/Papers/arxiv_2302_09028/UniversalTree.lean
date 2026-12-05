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

public import Papers.arxiv_2302_09028.OnlineGame

/-!
# Universal $t$-Tree Construction for the Online Coloring Game (`arXiv:2302.09028`)

This module formalizes the $N$-depth universal red-blue $t$-tree construction used in the forward
direction of the game equivalence lemma in Peter Bradshaw, *Fractional colorings of partial
$t$-trees with no large clique* (`Fractional.tex`,
`arXiv:2302.09028`).

## Main declarations

- `Papers.arxiv_2302_09028.exists_universalBlueGraph`
- `Papers.arxiv_2302_09028.exists_universalBlueGraph_cliqueNum_le`

## Source correspondence

Corresponds to the universal $t$-tree construction in the forward direction of `\label{lem:game}`
in `Fractional.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_09028

open MeasureTheory

section UniversalTTree

private def attachList {n : ℕ} (G : SimpleGraph (Fin n))
    (sel : Finset (Fin n) × Finset (Fin n) → Finset (Fin n)) :
    ∀ L : List (Finset (Fin n) × Finset (Fin n)), SimpleGraph (Fin (n + L.length))
  | [] => G
  | p :: rest =>
    attachFinCliqueGraph (attachList G sel rest) ((sel p).map (Fin.castAddEmb rest.length))

private lemma attachList_adj_castAdd {n : ℕ} (G : SimpleGraph (Fin n))
    (sel : Finset (Fin n) × Finset (Fin n) → Finset (Fin n))
    (L : List (Finset (Fin n) × Finset (Fin n))) (u v : Fin n) :
    (attachList G sel L).Adj (u.castAdd L.length) (v.castAdd L.length) ↔ G.Adj u v := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    have hu : u.castAdd (p :: rest).length = (u.castAdd rest.length).castSucc := Fin.ext rfl
    have hv : v.castAdd (p :: rest).length = (v.castAdd rest.length).castSucc := Fin.ext rfl
    change (attachFinCliqueGraph (attachList G sel rest)
      ((sel p).map (Fin.castAddEmb rest.length))).Adj
      (u.castAdd (p :: rest).length) (v.castAdd (p :: rest).length) ↔ G.Adj u v
    rw [hu, hv, attachFinCliqueGraph_adj_castSucc_castSucc, ih]

private lemma isTTree_attachList {n t : ℕ} {H : SimpleGraph (Fin n)} (hH : H.IsTTree t)
    {L : List (Finset (Fin n) × Finset (Fin n))} (hL : ∀ p ∈ L, H.IsNClique t p.1) :
    (attachList H Prod.fst L).IsTTree t := by
  induction L with
  | nil => exact hH
  | cons p rest ih =>
    have hrest := ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))
    have hp := hL p (List.mem_cons_self ..)
    have hK' : (attachList H Prod.fst rest).IsNClique t
        (p.1.map (Fin.castAddEmb rest.length)) := by
      refine ⟨?_, by simp [hp.card_eq]⟩
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      rw [Fin.castAddEmb_apply, Fin.castAddEmb_apply, attachList_adj_castAdd]
      exact hp.isClique ha hb fun h ↦ hne (congrArg (Fin.castAddEmb rest.length) h)
    exact isTTree_attachFinCliqueGraph hrest hK'

private lemma attachList_le {n : ℕ} {H B : SimpleGraph (Fin n)} (hBH : B ≤ H)
    {L : List (Finset (Fin n) × Finset (Fin n))} (hL : ∀ p ∈ L, p.2 ⊆ p.1) :
    attachList B Prod.snd L ≤ attachList H Prod.fst L := by
  induction L with
  | nil => exact hBH
  | cons p rest ih =>
    exact attachFinCliqueGraph_mono (ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))
      (Finset.map_subset_map.mpr (hL p (List.mem_cons_self ..)))

private lemma cliqueFree_attachList {n ω : ℕ} {B : SimpleGraph (Fin n)}
    (hB : B.CliqueFree (ω + 1)) {L : List (Finset (Fin n) × Finset (Fin n))}
    (hL : ∀ p ∈ L, ∀ T : Finset (Fin n), T ⊆ p.2 → ¬ B.IsNClique ω T) :
    (attachList B Prod.snd L).CliqueFree (ω + 1) := by
  classical
  induction L with
  | nil => exact hB
  | cons p rest ih =>
    have hrest := ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))
    have hS := hL p (List.mem_cons_self ..)
    rw [attachList, attachFinCliqueGraph_cliqueFree_iff]
    refine ⟨hrest, fun T hTS hT ↦ ?_⟩
    let emb := Fin.castAddEmb (n := n) rest.length
    let T₀ : Finset (Fin n) := T.preimage emb emb.injective.injOn
    have hT₀_map : T₀.map emb = T := by
      ext x; simp only [Finset.mem_map, Finset.mem_preimage, T₀]
      refine ⟨fun ⟨u, hu, hx⟩ ↦ hx ▸ hu, fun hx ↦ ?_⟩
      obtain ⟨u, _, hux⟩ := Finset.mem_map.mp (hTS hx)
      exact ⟨u, hux.symm ▸ hx, hux⟩
    have hT₀_sub : T₀ ⊆ p.2 := fun u hu ↦ by
      obtain ⟨v, hv, heqv⟩ := Finset.mem_map.mp (hTS (hT₀_map ▸ Finset.mem_map_of_mem emb hu))
      exact (emb.injective heqv) ▸ hv
    have hcard : T₀.card = ω := by
      have hc := hT.card_eq; rw [← hT₀_map, Finset.card_map] at hc; exact hc
    refine hS T₀ hT₀_sub ⟨fun a ha b hb hne ↦ ?_, hcard⟩
    have hadj := hT.isClique (hT₀_map ▸ Finset.mem_map_of_mem emb ha)
      (hT₀_map ▸ Finset.mem_map_of_mem emb hb) (emb.injective.ne hne)
    simpa [emb, Fin.castAddEmb_apply, attachList_adj_castAdd] using hadj

private lemma exists_newVertex_attachList {n : ℕ} (H B : SimpleGraph (Fin n))
    {L : List (Finset (Fin n) × Finset (Fin n))} {K S : Finset (Fin n)} (hmem : (K, S) ∈ L) :
    ∃ v : Fin (n + L.length),
      (∀ u : Fin n, v ≠ u.castAdd L.length) ∧
      (∀ u : Fin n, (attachList H Prod.fst L).Adj (u.castAdd L.length) v ↔ u ∈ K) ∧
      (∀ u : Fin n, (attachList B Prod.snd L).Adj (u.castAdd L.length) v ↔ u ∈ S) := by
  induction L with
  | nil => simp at hmem
  | cons p rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · refine ⟨Fin.last (n + rest.length), fun u heq ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
      · have hval := congrArg Fin.val heq
        simp only [Fin.val_last, Fin.val_castAdd] at hval; omega
      · have hu : u.castAdd ((K, S) :: rest).length = (u.castAdd rest.length).castSucc := rfl
        change (attachFinCliqueGraph (attachList H Prod.fst rest)
          (K.map (Fin.castAddEmb rest.length))).Adj
          (u.castAdd ((K, S) :: rest).length) (Fin.last (n + rest.length)) ↔ u ∈ K
        rw [hu, attachFinCliqueGraph_adj_castSucc_last]; simp
      · have hu : u.castAdd ((K, S) :: rest).length = (u.castAdd rest.length).castSucc := rfl
        change (attachFinCliqueGraph (attachList B Prod.snd rest)
          (S.map (Fin.castAddEmb rest.length))).Adj
          (u.castAdd ((K, S) :: rest).length) (Fin.last (n + rest.length)) ↔ u ∈ S
        rw [hu, attachFinCliqueGraph_adj_castSucc_last]; simp
    · obtain ⟨v, hv_ne, hvH, hvB⟩ := ih hrest
      refine ⟨v.castSucc, fun u heq ↦ hv_ne u (Fin.ext (by simpa using congrArg Fin.val heq)),
        fun u ↦ ?_, fun u ↦ ?_⟩
      · have hu : u.castAdd (p :: rest).length = (u.castAdd rest.length).castSucc := rfl
        change (attachFinCliqueGraph (attachList H Prod.fst rest) _).Adj
          (u.castAdd (p :: rest).length) v.castSucc ↔ u ∈ K
        rw [hu, attachFinCliqueGraph_adj_castSucc_castSucc, hvH]
      · have hu : u.castAdd (p :: rest).length = (u.castAdd rest.length).castSucc := rfl
        change (attachFinCliqueGraph (attachList B Prod.snd rest) _).Adj
          (u.castAdd (p :: rest).length) v.castSucc ↔ u ∈ S
        rw [hu, attachFinCliqueGraph_adj_castSucc_castSucc, hvB]

private noncomputable def legalPairs {n : ℕ} (t ω : ℕ) (H B : SimpleGraph (Fin n)) :
    List (Finset (Fin n) × Finset (Fin n)) := by
  classical
  exact (Finset.univ.filter fun p : Finset (Fin n) × Finset (Fin n) ↦
    H.IsNClique t p.1 ∧ p.2 ⊆ p.1 ∧
      ∀ T : Finset (Fin n), T ⊆ p.2 → ¬ B.IsNClique ω T).toList

private lemma mem_legalPairs_iff {n t ω : ℕ} {H B : SimpleGraph (Fin n)}
    {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ legalPairs t ω H B ↔
      H.IsNClique t p.1 ∧ p.2 ⊆ p.1 ∧
        ∀ T : Finset (Fin n), T ⊆ p.2 → ¬ B.IsNClique ω T := by
  classical
  simp [legalPairs]

private noncomputable def univGraph (t ω : ℕ) :
    ℕ → Σ n : ℕ, SimpleGraph (Fin n) × SimpleGraph (Fin n)
  | 0 => ⟨t, ⊤, ⊥⟩
  | d + 1 =>
    let cur := univGraph t ω d
    let L := legalPairs t ω cur.2.1 cur.2.2
    ⟨cur.1 + L.length, attachList cur.2.1 Prod.fst L, attachList cur.2.2 Prod.snd L⟩

private noncomputable def univN (t ω d : ℕ) : ℕ := (univGraph t ω d).1

private noncomputable def univH (t ω d : ℕ) : SimpleGraph (Fin (univN t ω d)) :=
  (univGraph t ω d).2.1

private noncomputable def univB (t ω d : ℕ) : SimpleGraph (Fin (univN t ω d)) :=
  (univGraph t ω d).2.2

private lemma univN_succ (t ω d : ℕ) :
    univN t ω (d + 1) = univN t ω d + (legalPairs t ω (univH t ω d) (univB t ω d)).length := rfl

private noncomputable def univStepEmbed (t ω d : ℕ) :
    Fin (univN t ω d) ↪ Fin (univN t ω (d + 1)) :=
  Fin.castAddEmb (legalPairs t ω (univH t ω d) (univB t ω d)).length

private lemma univH_isTTree (t ω d : ℕ) : (univH t ω d).IsTTree t := by
  induction d with
  | zero => exact SimpleGraph.isTTree_top_fin t
  | succ d ih => exact isTTree_attachList ih fun _ hp ↦ (mem_legalPairs_iff.mp hp).1

private lemma univB_le_univH (t ω d : ℕ) : univB t ω d ≤ univH t ω d := by
  induction d with
  | zero => exact bot_le
  | succ d ih => exact attachList_le ih fun _ hp ↦ (mem_legalPairs_iff.mp hp).2.1

private lemma univB_cliqueFree (t ω d : ℕ) (hω : 1 ≤ ω) :
    (univB t ω d).CliqueFree (ω + 1) := by
  induction d with
  | zero => exact SimpleGraph.cliqueFree_bot (by omega)
  | succ d ih => exact cliqueFree_attachList ih fun _ hp ↦ (mem_legalPairs_iff.mp hp).2.2

private lemma univStepEmbed_adj_H (t ω d : ℕ) (u v : Fin (univN t ω d)) :
    (univH t ω (d + 1)).Adj (univStepEmbed t ω d u) (univStepEmbed t ω d v) ↔
      (univH t ω d).Adj u v :=
  attachList_adj_castAdd (univH t ω d) Prod.fst _ u v

private lemma univStepEmbed_adj_B (t ω d : ℕ) (u v : Fin (univN t ω d)) :
    (univB t ω (d + 1)).Adj (univStepEmbed t ω d u) (univStepEmbed t ω d v) ↔
      (univB t ω d).Adj u v :=
  attachList_adj_castAdd (univB t ω d) Prod.snd _ u v

private lemma exists_newVertex_univGraph {t ω d : ℕ}
    {K S : Finset (Fin (univN t ω d))} (hK : (univH t ω d).IsNClique t K) (hSK : S ⊆ K)
    (hS : ∀ T : Finset (Fin (univN t ω d)), T ⊆ S → ¬ (univB t ω d).IsNClique ω T) :
    ∃ v : Fin (univN t ω (d + 1)),
      (∀ u : Fin (univN t ω d), v ≠ univStepEmbed t ω d u) ∧
      (∀ u : Fin (univN t ω d), (univH t ω (d + 1)).Adj (univStepEmbed t ω d u) v ↔ u ∈ K) ∧
      (∀ u : Fin (univN t ω d), (univB t ω (d + 1)).Adj (univStepEmbed t ω d u) v ↔ u ∈ S) :=
  exists_newVertex_attachList (univH t ω d) (univB t ω d)
    (mem_legalPairs_iff.mpr ⟨hK, hSK, hS⟩)

private noncomputable def univLiftEmbed (t ω d₁ : ℕ) :
    ∀ {d₂ : ℕ}, d₁ ≤ d₂ → Fin (univN t ω d₁) ↪ Fin (univN t ω d₂)
  | 0, h => (Nat.eq_zero_of_le_zero h) ▸ Function.Embedding.refl _
  | d₂ + 1, h =>
    if heq : d₁ = d₂ + 1 then heq ▸ Function.Embedding.refl _
    else (univLiftEmbed t ω d₁ (by omega)).trans (univStepEmbed t ω d₂)

private lemma univLiftEmbed_self (t ω d : ℕ) :
    univLiftEmbed t ω d le_rfl = Function.Embedding.refl _ := by
  cases d <;> simp [univLiftEmbed]

private lemma univLiftEmbed_succ_right {t ω d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    univLiftEmbed t ω d₁ (by omega : d₁ ≤ d₂ + 1) =
      (univLiftEmbed t ω d₁ h).trans (univStepEmbed t ω d₂) := by
  rw [univLiftEmbed]; split_ifs <;> [omega; rfl]

private lemma univLiftEmbed_stepEmbed {t ω d₁ d₂ : ℕ} (h : d₁ + 1 ≤ d₂)
    (x : Fin (univN t ω d₁)) :
    univLiftEmbed t ω (d₁ + 1) h (univStepEmbed t ω d₁ x) =
      univLiftEmbed t ω d₁ (by omega) x := by
  induction d₂ with
  | zero => omega
  | succ d₂ ih =>
    by_cases heq : d₁ + 1 = d₂ + 1
    · obtain rfl : d₁ = d₂ := by omega
      rw [univLiftEmbed_self, univLiftEmbed_succ_right le_rfl, univLiftEmbed_self]; rfl
    · have h12 : d₁ + 1 ≤ d₂ := by omega
      rw [univLiftEmbed_succ_right h12, univLiftEmbed_succ_right (by omega : d₁ ≤ d₂)]
      simp [Function.Embedding.trans_apply, ih h12]

private lemma univLiftEmbed_adj_B {t ω d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (u v : Fin (univN t ω d₁)) :
    (univB t ω d₂).Adj (univLiftEmbed t ω d₁ h u) (univLiftEmbed t ω d₁ h v) ↔
      (univB t ω d₁).Adj u v := by
  induction d₂ with
  | zero =>
    obtain rfl : d₁ = 0 := Nat.eq_zero_of_le_zero h
    rw [univLiftEmbed_self]; rfl
  | succ d₂ ih =>
    by_cases heq : d₁ = d₂ + 1
    · subst heq; rw [univLiftEmbed_self]; rfl
    · have h12 : d₁ ≤ d₂ := by omega
      rw [univLiftEmbed_succ_right h12]
      simp only [Function.Embedding.trans_apply]
      rw [univStepEmbed_adj_B, ih h12]

private lemma adj_snocEmbed_iff {n m k : ℕ} {G₁ : SimpleGraph (Fin n)}
    {G₂ : SimpleGraph (Fin m)} {K : Finset (Fin n)} {f : Fin n ↪ Fin m}
    {step : Fin m ↪ Fin k} {G₃ : SimpleGraph (Fin k)} {vStar : Fin k}
    (hf : ∀ u v, G₁.Adj u v ↔ G₂.Adj (f u) (f v))
    (hstep : ∀ x y, G₃.Adj (step x) (step y) ↔ G₂.Adj x y)
    (hv : ∀ x : Fin m, G₃.Adj (step x) vStar ↔ x ∈ K.map f) :
    ∀ x y : Fin (n + 1),
      (attachFinCliqueGraph G₁ K).Adj x y ↔
        G₃.Adj (Fin.lastCases vStar (fun u ↦ step (f u)) x)
          (Fin.lastCases vStar (fun u ↦ step (f u)) y) := by
  intro x y
  induction x using Fin.lastCases <;> induction y using Fin.lastCases
  · simp [SimpleGraph.irrefl]
  · rename_i y
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, attachFinCliqueGraph_adj_last_castSucc]
    rw [SimpleGraph.adj_comm, hv (f y), Finset.mem_map' f]
  · rename_i x
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, attachFinCliqueGraph_adj_castSucc_last]
    rw [hv (f x), Finset.mem_map' f]
  · rename_i x y
    simp only [Fin.lastCases_castSucc, attachFinCliqueGraph_adj_castSucc_castSucc]
    rw [hstep (f x) (f y), hf x y]

private lemma aliceWinsFrom_universal {t ω M : ℕ} {C : Set ℝ}
    {ψ : Fin (univN t ω M) → Set ℝ}
    (hψ_meas : ∀ x, MeasurableSet (ψ x) ∧ volume (ψ x) = 1 ∧ ψ x ⊆ C)
    (hψ_adj : ∀ ⦃x y⦄, (univB t ω M).Adj x y → Disjoint (ψ x) (ψ y)) :
    ∀ (rem i d : ℕ) (hd : d + rem ≤ M)
      (H B : SimpleGraph (Fin (t + i))) (f : Fin (t + i) ↪ Fin (univN t ω d)),
      (∀ u v, H.Adj u v ↔ (univH t ω d).Adj (f u) (f v)) →
      (∀ u v, B.Adj u v ↔ (univB t ω d).Adj (f u) (f v)) →
      AliceWinsFrom t ω C i rem H B
        (fun u ↦ ψ (univLiftEmbed t ω d (by omega) (f u))) := by
  intro rem
  induction rem with
  | zero => intro i d _ H B f _ _; simp
  | succ rem ih =>
    intro i d hd H B f hfH hfB
    rw [aliceWinsFrom_succ_iff]
    intro K S hbob
    let Ku : Finset (Fin (univN t ω d)) := K.map f
    let Su : Finset (Fin (univN t ω d)) := S.map f
    have hKu_cl : (univH t ω d).IsNClique t Ku := by
      refine ⟨?_, by simp [Ku, hbob.isNClique.card_eq]⟩
      rw [Finset.coe_map]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact (hfH a b).mp (hbob.isNClique.isClique ha hb fun h ↦ hne (congrArg f h))
    have hSu_sub : Su ⊆ Ku := Finset.map_subset_map.mpr hbob.subset
    have hSu_cf : ∀ T : Finset (Fin (univN t ω d)), T ⊆ Su → ¬ (univB t ω d).IsNClique ω T := by
      intro T hT_sub hT_cl
      let T₀ : Finset (Fin (t + i)) := T.preimage f f.injective.injOn
      have hT₀_map : T₀.map f = T := by
        ext x; simp only [Finset.mem_map, Finset.mem_preimage, T₀]
        refine ⟨fun ⟨u, hu, hx⟩ ↦ hx ▸ hu, fun hx ↦ ?_⟩
        obtain ⟨u, _, hux⟩ := Finset.mem_map.mp (hT_sub hx)
        exact ⟨u, hux.symm ▸ hx, hux⟩
      have hT₀_sub : T₀ ⊆ S := fun u hu ↦ by
        obtain ⟨v, hv, hfv⟩ := Finset.mem_map.mp (hT_sub (hT₀_map ▸ Finset.mem_map_of_mem f hu))
        exact (f.injective hfv) ▸ hv
      have hcard : T₀.card = ω := by
        have hc := hT_cl.card_eq; rw [← hT₀_map, Finset.card_map] at hc; exact hc
      refine (attachFinCliqueGraph_cliqueFree_iff.mp hbob.cliqueFree).2 T₀ hT₀_sub
        ⟨fun a ha b hb hne ↦ ?_, hcard⟩
      exact (hfB a b).mpr (hT_cl.isClique (hT₀_map ▸ Finset.mem_map_of_mem f ha)
        (hT₀_map ▸ Finset.mem_map_of_mem f hb) (f.injective.ne hne))
    obtain ⟨vStar, hv_ne, hvH, hvB⟩ := exists_newVertex_univGraph hKu_cl hSu_sub hSu_cf
    let f'Fun : Fin (t + (i + 1)) → Fin (univN t ω (d + 1)) :=
      Fin.lastCases vStar (fun u ↦ univStepEmbed t ω d (f u))
    have hf'Inj : Function.Injective f'Fun := by
      intro x y hxy
      induction x using Fin.lastCases <;> induction y using Fin.lastCases
      · rfl
      · rename_i y; dsimp [f'Fun] at hxy
        rw [Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
        exact False.elim (hv_ne (f y) hxy)
      · rename_i x; dsimp [f'Fun] at hxy
        rw [Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
        exact False.elim (hv_ne (f x) hxy.symm)
      · rename_i x y; dsimp [f'Fun] at hxy
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at hxy
        exact congrArg Fin.castSucc (f.injective ((univStepEmbed t ω d).injective hxy))
    let f' : Fin (t + (i + 1)) ↪ Fin (univN t ω (d + 1)) := ⟨f'Fun, hf'Inj⟩
    let A : Set ℝ := ψ (univLiftEmbed t ω (d + 1) (by omega) vStar)
    have hA : IsLegalAliceResponse C
        (fun u ↦ ψ (univLiftEmbed t ω d (by omega) (f u))) S A := by
      refine (isLegalAliceResponse_iff _ _ _ _).mpr
        ⟨(hψ_meas _).1, (hψ_meas _).2.1, (hψ_meas _).2.2, fun u hu ↦ ?_⟩
      have hadj1 := (hvB (f u)).mpr (Finset.mem_map_of_mem f hu)
      have hadjM := (univLiftEmbed_adj_B (t := t) (ω := ω) (by omega : d + 1 ≤ M) _ _).mpr hadj1
      rw [univLiftEmbed_stepEmbed] at hadjM
      exact (hψ_adj hadjM).symm
    have hsnoc : Fin.snoc (fun u ↦ ψ (univLiftEmbed t ω d (by omega) (f u))) A =
        fun u ↦ ψ (univLiftEmbed t ω (d + 1) (by omega) (f' u)) := by
      funext u
      induction u using Fin.lastCases with
      | last => simp [A, f', f'Fun, Fin.snoc_last]
      | cast j =>
        have hj : f' j.castSucc = univStepEmbed t ω d (f j) := by simp [f', f'Fun]
        rw [Fin.snoc_castSucc, hj, univLiftEmbed_stepEmbed]
    refine ⟨A, hA, ?_⟩
    rw [hsnoc]
    exact ih (i + 1) (d + 1) (by omega) (attachFinCliqueGraph H K) (attachFinCliqueGraph B S) f'
      (adj_snocEmbed_iff hfH (univStepEmbed_adj_H t ω d) (fun x ↦ hvH x))
      (adj_snocEmbed_iff hfB (univStepEmbed_adj_B t ω d) (fun x ↦ hvB x))

/-- Existence of a finite `N`-depth universal `(ω + 1)`-clique-free partial `t`-tree `B` such
that any real number `k` upper-bounding `B.fractionalChromaticNumber` yields a winning strategy
for Alice in the `N`-turn online coloring game using `(0, k)`. -/
theorem exists_universalBlueGraph (t ω N : ℕ) (hω : 1 ≤ ω) :
    ∃ (n : ℕ) (B : SimpleGraph (Fin n)),
      B.IsPartialTTree t ∧ B.CliqueFree (ω + 1) ∧
        ∀ k : ℝ, B.fractionalChromaticNumber ≤ k →
          AliceHasWinningStrategy t ω N (Set.Ioo 0 k) := by
  refine ⟨univN t ω N, univB t ω N, ⟨univN t ω N, univH t ω N, univH_isTTree t ω N,
    (SimpleGraph.Copy.ofLE _ _ (univB_le_univH t ω N)).isContained⟩,
    univB_cliqueFree t ω N hω, fun k hk ↦ ?_⟩
  obtain ⟨ψ, hψ, hψ_sub⟩ := SimpleGraph.exists_isMeasurableFractionalColoring_subset_Ioo hk
  refine (aliceHasWinningStrategy_iff _ _ _ _).mpr
    ⟨fun u ↦ ψ (univLiftEmbed t ω 0 (Nat.zero_le N) u),
      (isValidGamePosition_iff _ _ _ _ _ _ _).mpr ⟨SimpleGraph.isTTree_top_fin t, bot_le,
        SimpleGraph.cliqueFree_bot (by omega), fun u ↦ ⟨hψ.measurableSet _, hψ.volume_eq_one _,
          hψ_sub _⟩, fun u v hadj ↦ by simp at hadj⟩, ?_⟩
  exact aliceWinsFrom_universal
    (fun x ↦ ⟨hψ.measurableSet x, hψ.volume_eq_one x, hψ_sub x⟩)
    (fun _ _ hadj ↦ hψ.disjoint_of_adj hadj)
    N 0 0 (by omega) ⊤ ⊥ (Function.Embedding.refl (Fin t))
    (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)

/-- Variant of `exists_universalBlueGraph` recording `B.cliqueNum ≤ ω` when `1 ≤ ω`. -/
theorem exists_universalBlueGraph_cliqueNum_le (t ω N : ℕ) (hω : 1 ≤ ω) :
    ∃ (n : ℕ) (B : SimpleGraph (Fin n)),
      B.IsPartialTTree t ∧ B.cliqueNum ≤ ω ∧
        ∀ k : ℝ, B.fractionalChromaticNumber ≤ k →
          AliceHasWinningStrategy t ω N (Set.Ioo 0 k) := by
  obtain ⟨n, B, hpt, hcf, hwin⟩ := exists_universalBlueGraph t ω N hω
  exact ⟨n, B, hpt, cliqueNum_le_of_cliqueFree_succ hcf, hwin⟩

end UniversalTTree

end Papers.arxiv_2302_09028
