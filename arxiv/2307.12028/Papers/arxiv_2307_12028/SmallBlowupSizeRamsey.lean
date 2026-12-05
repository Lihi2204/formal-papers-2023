module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Marc Kaufmann, David
   Munhá Correia, Kalina Petrova, Raphael Steiner, "Size‐Ramsey Numbers of Structurally Sparse
   Graphs", arXiv:2307.12028 (v1), https://arxiv.org/abs/2307.12028v1, DOI:
   https://doi.org/10.1002/rsa.70059. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2307_12028.ColoredBlowupRegularity

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Deterministic Blow-Up Embedding and Small-Blowup Size-Ramsey Bound

This module formalizes the second half of Section 3 (`main.tex`,
lines 571–599) of Draganić, Kaufmann, Munhá Correia, Petrova, and Steiner (*Size-Ramsey numbers of
structurally sparse graphs*, `arXiv:2307.12028`), re-exporting `ColoredBlowupRegularity` and
proving:

1. **Bounded-degree graph `(Δ + 1)`-coloring**: `exists_coloring_of_ncard_neighborSet_le`.
2. **Deterministic blow-up embedding (`main.tex:594–598`)**:
   `isContained_of_isLowerDensePair_blowup` embeds any bounded-degree subgraph of `T ⊠ K_s` into
   any lower-dense blow-up of `T ⊠ K_{Δ + 1}`.
3. **Lemma 3.4 (`\label{lem:smallblowupsizeramsey}`, `main.tex:571–573`)**:
   `exists_ramsey_host_of_isContained_tree_strongProd`,
   `diagSizeRamseyNumber_le_of_isContained_tree_strongProd`, and
   `diagSizeRamseyNumber_le_of_isContained_tree_strongProd_degree`.
-/

public section

namespace Papers.arxiv_2307_12028

open Finset
open scoped SimpleGraph

private lemma Iso.ncard_neighborSet_eq' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  have himg : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact e.map_adj_iff.mpr hz, fun hw ↦
      ⟨e.symm w, by simpa using e.symm.map_adj_iff.mpr hw, e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma Iso.ncard_edgeSet_eq'' {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : (Sym2.map e) '' G.edgeSet = H.edgeSet := by
    ext s; induction s using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
      refine ⟨?_, fun hxy ↦ ⟨s(e.symm x, e.symm y), by simpa using e.symm.map_adj_iff.mpr hxy,
        by simp [Sym2.map_mk]⟩⟩
      rintro ⟨s', hs', heq⟩
      induction s' using Sym2.ind with
      | _ a b => rw [Sym2.map_mk] at heq; have hadj := e.map_adj_iff.mpr hs'
                 rwa [← SimpleGraph.mem_edgeSet, heq] at hadj
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

private noncomputable def comapEquivIso {V W : Type*} (H : SimpleGraph V) (e : V ≃ W) :
    H ≃g H.comap e.symm where
  toEquiv := e
  map_rel_iff' {a b} := by change H.Adj (e.symm (e a)) (e.symm (e b)) ↔ H.Adj a b; simp

private lemma comapEquivIso_ncard_le {V W : Type*} {H : SimpleGraph V} (e : V ≃ W) {Δ : ℕ}
    (hdeg : ∀ v : V, (H.neighborSet v).ncard ≤ Δ) (w : W) :
    ((H.comap e.symm).neighborSet w).ncard ≤ Δ := by
  have heq := Iso.ncard_neighborSet_eq' (comapEquivIso H e) (e.symm w)
  rw [show comapEquivIso H e (e.symm w) = w from e.apply_symm_apply w] at heq
  exact heq ▸ hdeg (e.symm w)

private lemma ncard_edgeSet_le_mul_of_ncard_neighborSet_le {V : Type*} [Finite V]
    (G : SimpleGraph V) {d : ℕ} (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ d) :
    2 * G.edgeSet.ncard ≤ Nat.card V * d := by
  classical
  let _ := Fintype.ofFinite V
  calc 2 * G.edgeSet.ncard = 2 * #G.edgeFinset := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    _ = ∑ v : V, G.degree v := (G.sum_degrees_eq_twice_card_edges).symm
    _ ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ ↦ by
        simpa [SimpleGraph.ncard_neighborSet] using hdeg v
    _ = Nat.card V * d := by simp [Nat.card_eq_fintype_card]


/-! ### 5. Lemma 3.4: Deterministic Blow-Up Embedding and Small-Blowup Size-Ramsey Bound -/

section SmallBlowupSizeRamsey

private lemma exists_coloring_fin_of_ncard_neighborSet_le (Δ n : ℕ)
    (G : SimpleGraph (Fin n)) (hdeg : ∀ v : Fin n, (G.neighborSet v).ncard ≤ Δ) :
    G.Colorable (Δ + 1) := by
  classical
  have hpref : ∀ t ≤ n, ∃ c : Fin n → Fin (Δ + 1),
      ∀ u v : Fin n, u.1 < t → v.1 < t → G.Adj u v → c u ≠ c v := by
    intro t ht; induction t with
    | zero => exact ⟨fun _ ↦ 0, fun u _ hu ↦ absurd hu (Nat.not_lt_zero _)⟩
    | succ t ih =>
      obtain ⟨c, hc⟩ := ih (by omega)
      let x : Fin n := ⟨t, ht⟩
      let past := Finset.univ.filter fun u : Fin n ↦ u.1 < t ∧ G.Adj u x
      have hcard_past : #past ≤ Δ := ((Set.ncard_coe_finset _).symm.trans_le
        (Set.ncard_le_ncard (fun u hu ↦ (Finset.mem_filter.mp hu).2.2.symm)
          (Set.toFinite _))).trans (hdeg x)
      have hcard_used : #(past.image c) < #(Finset.univ : Finset (Fin (Δ + 1))) :=
        (Finset.card_image_le.trans hcard_past).trans_lt (by rw [Finset.card_fin]; omega)
      obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_used
      refine ⟨Function.update c x col, fun u v hu hv huv ↦ ?_⟩
      by_cases hux : u = x
      · subst hux; have hv_ne : v ≠ x := (G.ne_of_adj huv).symm
        rw [Function.update_self, Function.update_of_ne hv_ne]
        exact fun heq ↦ hcol (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by have : v.1 ≠ t := fun h ↦ hv_ne (Fin.ext h); omega, huv.symm⟩, heq.symm⟩)
      · by_cases hvx : v = x
        · subst hvx; rw [Function.update_of_ne hux, Function.update_self]
          exact fun heq ↦ hcol (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have : u.1 ≠ t := fun h ↦ hux (Fin.ext h); omega, huv⟩, heq⟩)
        · rw [Function.update_of_ne hux, Function.update_of_ne hvx]
          exact hc u v (by have : u.1 ≠ t := fun h ↦ hux (Fin.ext h); omega)
            (by have : v.1 ≠ t := fun h ↦ hvx (Fin.ext h); omega) huv
  obtain ⟨c, hc⟩ := hpref n le_rfl
  exact ⟨SimpleGraph.Coloring.mk c fun {u v} huv ↦ hc u v u.isLt v.isLt huv⟩

theorem exists_coloring_of_ncard_neighborSet_le {V : Type*} [Finite V] (Δ : ℕ)
    (H : SimpleGraph V) (hdeg : ∀ v : V, (H.neighborSet v).ncard ≤ Δ) : H.Colorable (Δ + 1) := by
  classical
  cases nonempty_fintype V
  let e := Fintype.equivFin V
  obtain ⟨c⟩ := exists_coloring_fin_of_ncard_neighborSet_le Δ (Fintype.card V)
    (H.comap e.symm) (comapEquivIso_ncard_le e hdeg)
  exact ⟨c.comp (comapEquivIso H e).toHom⟩

private lemma isContained_of_isLowerDensePair_blowup_fin
    {I V : Type*} {Δ n s m : ℕ} {T : SimpleGraph I} {H : SimpleGraph (Fin n)} {F : SimpleGraph V}
    [DecidableRel F.Adj] (hdeg : ∀ v : Fin n, (H.neighborSet v).ncard ≤ Δ)
    (hHS : H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s)) (U : I × Fin (Δ + 1) → Finset V)
    (hdisj : Pairwise fun a b ↦ Disjoint (U a) (U b)) (hcardU : ∀ a, #(U a) = m)
    {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hε_bnd : (Δ : ℝ) * ε < (ρ / 2) ^ Δ / 2) (hm_bnd : (s : ℝ) < (ρ / 2) ^ Δ / 2 * (m : ℝ))
    (hε_ρ : ε ≤ ρ / 2)
    (hF_ld : ∀ ⦃a b : I × Fin (Δ + 1)⦄,
      (T ⊠ SimpleGraph.completeGraph (Fin (Δ + 1))).Adj a b →
        F.IsLowerDensePair ε ρ 1 (U a) (U b)) : H ⊑ F := by
  classical
  obtain ⟨f_HS⟩ := hHS
  let π₁ : Fin n → I := fun v ↦ (f_HS v).1
  let H_bag (i : I) := H.induce {v : Fin n | π₁ v = i}
  have hbag_col : ∀ i : I, (H_bag i).Colorable (Δ + 1) := fun i ↦
    exists_coloring_of_ncard_neighborSet_le Δ (H_bag i) fun v ↦
      ((Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le
        (Set.ncard_le_ncard (by rintro w ⟨u, hu, rfl⟩; exact hu) (Set.toFinite _))).trans
        (hdeg v.1)
  let col_bag : ∀ i : I, (H_bag i).Coloring (Fin (Δ + 1)) := fun i ↦ (hbag_col i).some
  let target : Fin n → I × Fin (Δ + 1) := fun v ↦ (π₁ v, col_bag (π₁ v) ⟨v, rfl⟩)
  have htarget_adj : ∀ ⦃u v : Fin n⦄, H.Adj u v →
      (T ⊠ SimpleGraph.completeGraph (Fin (Δ + 1))).Adj (target u) (target v) := by
    intro u v huv; have hprod := f_HS.toHom.map_adj huv
    rw [SimpleGraph.strongProd_adj] at hprod ⊢
    rcases eq_or_ne (π₁ u) (π₁ v) with hπ | hπ
    · have hcol_ne : col_bag (π₁ u) ⟨u, rfl⟩ ≠ col_bag (π₁ v) ⟨v, rfl⟩ := by
        have hne := (col_bag (π₁ u)).valid (v := ⟨u, rfl⟩) (w := ⟨v, hπ.symm⟩) huv
        intro heq; apply hne
        have hcast : ∀ {i₁ i₂ : I} (h : i₁ = i₂) (hu₁ : π₁ v = i₁) (hu₂ : π₁ v = i₂),
            col_bag i₁ ⟨v, hu₁⟩ = col_bag i₂ ⟨v, hu₂⟩ := by rintro _ _ rfl _ _; rfl
        exact heq.trans (hcast hπ.symm rfl hπ.symm)
      exact ⟨fun h ↦ hcol_ne (congrArg Prod.snd h), Or.inl hπ, Or.inr (by simpa using hcol_ne)⟩
    · have hne_t : target u ≠ target v := fun h ↦ hπ (Prod.ext_iff.mp h).1
      refine ⟨hne_t, Or.inr (hprod.2.1.resolve_left fun h ↦ hπ h), ?_⟩
      by_cases hcol : col_bag (π₁ u) ⟨u, rfl⟩ = col_bag (π₁ v) ⟨v, rfl⟩
      · exact Or.inl hcol
      · exact Or.inr (by simpa using hcol)
  have hfiber_card : ∀ a : I × Fin (Δ + 1), #{v : Fin n | target v = a} ≤ s := fun ⟨i, c⟩ ↦ by
    let g : {v : Fin n // target v = (i, c)} → Fin s := fun v ↦ (f_HS v.1).2
    have hg_inj : Function.Injective g := fun ⟨u, hu⟩ ⟨v, hv⟩ heq ↦ Subtype.ext <|
      f_HS.injective (Prod.ext ((congrArg Prod.fst hu).trans (congrArg Prod.fst hv).symm) heq)
    simpa [Fintype.card_subtype] using
      (Fintype.card_le_of_injective g hg_inj).trans_eq (Fintype.card_fin s)
  let pastNbrs (t : ℕ) (w : Fin n) := Finset.univ.filter fun u : Fin n ↦ u.1 < t ∧ H.Adj u w
  have hpastNbrs_le : ∀ t (w : Fin n), #(pastNbrs t w) ≤ Δ := fun t w ↦
    ((Set.ncard_coe_finset _).symm.trans_le (Set.ncard_le_ncard
      (fun u hu ↦ (Finset.mem_filter.mp hu).2.2.symm) (Set.toFinite _))).trans (hdeg w)
  let Cand (t : ℕ) (φ : Fin n → V) (w : Fin n) : Finset V :=
    (U (target w)).filter fun y ↦ ∀ u ∈ pastNbrs t w, F.Adj (φ u) y
  have hρ_half_pos : 0 < ρ / 2 := half_pos hρ0
  have hρ_half_le1 : ρ / 2 ≤ 1 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    by_contra hm0; push Not at hm0
    have : (ρ / 2) ^ Δ / 2 * (m : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hm0
    linarith [show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s]
  have hinv_good : ∀ (t : ℕ) (φ : Fin n → V),
      (∀ u : Fin n, u.1 < t → φ u ∈ U (target u)) →
      (∀ u v : Fin n, u.1 < t → v.1 < t → u ≠ v → φ u ≠ φ v) →
      (∀ u v : Fin n, u.1 < t → v.1 < t → H.Adj u v → F.Adj (φ u) (φ v)) →
      (∀ w : Fin n, t ≤ w.1 → (ρ / 2) ^ #(pastNbrs t w) * (m : ℝ) ≤ (#(Cand t φ w) : ℝ)) →
      t < n → ∃ φ' : Fin n → V,
        (∀ u : Fin n, u.1 < t + 1 → φ' u ∈ U (target u)) ∧
        (∀ u v : Fin n, u.1 < t + 1 → v.1 < t + 1 → u ≠ v → φ' u ≠ φ' v) ∧
        (∀ u v : Fin n, u.1 < t + 1 → v.1 < t + 1 → H.Adj u v → F.Adj (φ' u) (φ' v)) ∧
        (∀ w : Fin n, t + 1 ≤ w.1 →
          (ρ / 2) ^ #(pastNbrs (t + 1) w) * (m : ℝ) ≤ (#(Cand (t + 1) φ' w) : ℝ)) := by
    intro t φ hU hInj hAdj hCand ht
    let x : Fin n := ⟨t, ht⟩
    let futNbrs := Finset.univ.filter fun w : Fin n ↦ t + 1 ≤ w.1 ∧ H.Adj x w
    have hfut_le : #futNbrs ≤ Δ := ((Set.ncard_coe_finset _).symm.trans_le
      (Set.ncard_le_ncard (fun w hw ↦ (Finset.mem_filter.mp hw).2.2)
        (Set.toFinite _))).trans (hdeg x)
    let badDeg (w : Fin n) : Finset V :=
      if t + 1 ≤ w.1 ∧ H.Adj x w then (U (target x)).filter fun y ↦
        (#((Cand t φ w).filter fun z ↦ F.Adj y z) : ℝ) < (ρ / 2) * (#(Cand t φ w) : ℝ)
      else ∅
    have hbadDeg_le : ∀ w ∈ futNbrs, (#(badDeg w) : ℝ) ≤ ε * (m : ℝ) := fun w hw ↦ by
      obtain ⟨hw_ge, hxw⟩ := (Finset.mem_filter.mp hw).2
      dsimp only [badDeg]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hw_ge, hxw⟩ h]
      have hCand_size : (ρ / 2) ^ Δ * (m : ℝ) ≤ (#(Cand t φ w) : ℝ) :=
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hρ_half_pos.le hρ_half_le1 (hpastNbrs_le t w))
          (Nat.cast_nonneg m)).trans (hCand w (Nat.le_of_succ_le hw_ge))
      have hCand_pos : 0 < #(Cand t φ w) :=
        Nat.cast_pos.mp ((mul_pos (pow_pos hρ_half_pos Δ) hm_pos).trans_le hCand_size)
      have hX'_pos : 0 < (#(U (target x)) : ℝ) := by rw [hcardU (target x)]; exact hm_pos
      by_contra hgt; push Not at hgt
      set B := (U (target x)).filter fun y ↦
        (#((Cand t φ w).filter fun z ↦ F.Adj y z) : ℝ) < (ρ / 2) * (#(Cand t φ w) : ℝ)
      have hB_ge : ε * (#(U (target x)) : ℝ) ≤ (#B : ℝ) := by rw [hcardU (target x)]; exact hgt.le
      have hB_ne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
        ((mul_pos hε0 hX'_pos).trans_le hB_ge))
      have hY'_ge : ε * (#(U (target w)) : ℝ) ≤ (#(Cand t φ w) : ℝ) := by
        rw [hcardU (target w)]
        have hε_le : ε ≤ (ρ / 2) ^ Δ := by
          rcases Nat.eq_zero_or_pos Δ with rfl | hΔpos
          · simp only [pow_zero]; linarith
          · have h1Δ : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔpos
            have hpow : 0 ≤ (ρ / 2) ^ Δ / 2 := div_nonneg (pow_nonneg hρ_half_pos.le _) zero_le_two
            nlinarith
        exact (mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg m)).trans hCand_size
      have hdens := SimpleGraph.isLowerDensePair_iff.mp (hF_ld (htarget_adj hxw))
        B (Finset.filter_subset _ _) (Cand t φ w) (Finset.filter_subset _ _) hB_ge hY'_ge
      rw [SimpleGraph.edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_natCast] at hdens
      have hB_posR : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB_ne.card_pos
      have hY'_posR : (0 : ℝ) < (#(Cand t φ w) : ℝ) := Nat.cast_pos.mpr hCand_pos
      rw [le_div_iff₀ (mul_pos hB_posR hY'_posR)] at hdens
      have hsum_eq : (#(F.interedges B (Cand t φ w)) : ℝ) =
          ∑ y ∈ B, (#((Cand t φ w).filter fun z ↦ F.Adj y z) : ℝ) := by
        have hc : #(F.interedges B (Cand t φ w)) =
            ∑ y ∈ B, #((Cand t φ w).filter fun z ↦ F.Adj y z) := by
          rw [F.interedges_def, Finset.card_filter, Finset.sum_product]
          simp_rw [Finset.card_filter]
        rw [hc, Nat.cast_sum]
      have hsum_lt : (#(F.interedges B (Cand t φ w)) : ℝ) <
          ∑ _y ∈ B, (ρ / 2) * (#(Cand t φ w) : ℝ) := by
        rw [hsum_eq]
        exact Finset.sum_lt_sum_of_nonempty hB_ne fun y hy ↦ (Finset.mem_filter.mp hy).2
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt; nlinarith [mul_pos hB_posR hY'_posR]
    let usedInPart := (Finset.univ.filter fun u : Fin n ↦ u.1 < t ∧ target u = target x).image φ
    have hused_le : #usedInPart ≤ s := Finset.card_image_le.trans
      ((Finset.card_le_card fun _ hu ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩).trans (hfiber_card (target x)))
    let forbidden : Finset V := futNbrs.biUnion badDeg ∪ usedInPart
    have hforb_lt : (#forbidden : ℝ) < (#(Cand t φ x) : ℝ) := by
      have hfut_sum : (#(futNbrs.biUnion badDeg) : ℝ) ≤ (Δ : ℝ) * (ε * (m : ℝ)) :=
        (by exact_mod_cast Finset.card_biUnion_le :
          (#(futNbrs.biUnion badDeg) : ℝ) ≤ ∑ w ∈ futNbrs, (#(badDeg w) : ℝ)).trans
          ((Finset.sum_le_sum hbadDeg_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]) |>.trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hfut_le)
              (mul_nonneg hε0.le hm_pos.le)))
      have hused_R : (#usedInPart : ℝ) ≤ (s : ℝ) := by exact_mod_cast hused_le
      have hforb_le : (#forbidden : ℝ) ≤ (#(futNbrs.biUnion badDeg) : ℝ) + (#usedInPart : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hCand_x : (ρ / 2) ^ Δ * (m : ℝ) ≤ (#(Cand t φ x) : ℝ) :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ_half_pos.le hρ_half_le1
          (hpastNbrs_le t x)) (Nat.cast_nonneg m)).trans (hCand x le_rfl)
      have h1 : (Δ : ℝ) * (ε * (m : ℝ)) < ((ρ / 2) ^ Δ / 2) * (m : ℝ) := by
        rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hε_bnd hm_pos
      linarith
    have hdiff_pos : 0 < #(Cand t φ x \ forbidden) := by
      have hlt : #(Cand t φ x ∩ forbidden) < #(Cand t φ x) :=
        (Finset.card_le_card Finset.inter_subset_right).trans_lt (Nat.cast_lt.mp hforb_lt)
      have := Finset.card_sdiff_add_card_inter (Cand t φ x) forbidden; omega
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hdiff_pos
    obtain ⟨hy₀_cand, hy₀_not⟩ := Finset.mem_sdiff.mp hy₀
    have hy₀_U : y₀ ∈ U (target x) := (Finset.mem_filter.mp hy₀_cand).1
    have hy₀_nbr : ∀ u ∈ pastNbrs t x, F.Adj (φ u) y₀ := (Finset.mem_filter.mp hy₀_cand).2
    have hy₀_not_used : y₀ ∉ usedInPart := fun h ↦ hy₀_not (Finset.mem_union_right _ h)
    have hy₀_not_bad : ∀ w ∈ futNbrs, y₀ ∉ badDeg w := fun w hw hmem ↦
      hy₀_not (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨w, hw, hmem⟩))
    refine ⟨Function.update φ x y₀, ?_, ?_, ?_, ?_⟩
    · intro u hu; by_cases hux : u = x
      · subst hux; simpa using hy₀_U
      · rw [Function.update_of_ne hux]
        exact hU u (by have : u.1 ≠ t := fun h ↦ hux (Fin.ext h); omega)
    · intro u v hu hv huv; by_cases hux : u = x
      · subst hux; have hv_ne : v ≠ x := huv.symm
        have hv_lt : v.1 < t := by have : v.1 ≠ t := fun h ↦ hv_ne (Fin.ext h); omega
        rw [Function.update_self, Function.update_of_ne hv_ne]
        by_cases htv : target v = target x
        · exact fun heq ↦ hy₀_not_used (Finset.mem_image.mpr
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_lt, htv⟩, heq.symm⟩)
        · exact fun heq ↦ Finset.disjoint_left.mp (hdisj htv) (hU v hv_lt) (heq ▸ hy₀_U)
      · by_cases hvx : v = x
        · subst hvx; have hu_lt : u.1 < t := by have : u.1 ≠ t := fun h ↦ hux (Fin.ext h); omega
          rw [Function.update_of_ne hux, Function.update_self]
          by_cases htu : target u = target x
          · exact fun heq ↦ hy₀_not_used (Finset.mem_image.mpr
              ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lt, htu⟩, heq⟩)
          · exact fun heq ↦ Finset.disjoint_left.mp (hdisj htu) (hU u hu_lt) (heq ▸ hy₀_U)
        · rw [Function.update_of_ne hux, Function.update_of_ne hvx]
          exact hInj u v (by have : u.1 ≠ t := fun h ↦ hux (Fin.ext h); omega)
            (by have : v.1 ≠ t := fun h ↦ hvx (Fin.ext h); omega) huv
    · intro u v hu hv huv; by_cases hux : u = x
      · subst hux; have hv_ne : v ≠ x := (H.ne_of_adj huv).symm
        rw [Function.update_self, Function.update_of_ne hv_ne]
        exact (hy₀_nbr v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by have : v.1 ≠ t := fun h ↦ hv_ne (Fin.ext h); omega, huv.symm⟩)).symm
      · by_cases hvx : v = x
        · subst hvx; rw [Function.update_of_ne hux, Function.update_self]
          exact hy₀_nbr u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have : u.1 ≠ t := fun h ↦ hux (Fin.ext h); omega, huv⟩)
        · rw [Function.update_of_ne hux, Function.update_of_ne hvx]
          exact hAdj u v (by have : u.1 ≠ t := fun h ↦ hux (Fin.ext h); omega)
            (by have : v.1 ≠ t := fun h ↦ hvx (Fin.ext h); omega) huv
    · intro w hw
      have hupd_past : ∀ u ∈ pastNbrs t w, Function.update φ x y₀ u = φ u := fun u hu ↦ by
        have hux : u ≠ x := fun h ↦ Nat.lt_irrefl t
          (by have := (Finset.mem_filter.mp hu).2.1; rw [h] at this; exact this)
        exact Function.update_of_ne hux y₀ φ
      by_cases hxw : H.Adj x w
      · have hpast_ins : pastNbrs (t + 1) w = insert x (pastNbrs t w) := by
          ext u
          simp only [pastNbrs, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hu, huw⟩ ↦ ?_, fun h ↦ ?_⟩
          · by_cases hux : u = x
            · exact Or.inl hux
            · exact Or.inr ⟨by have : u.1 ≠ t := fun h ↦ hux (Fin.ext h); omega, huw⟩
          · rcases h with rfl | ⟨hu, huw⟩
            · exact ⟨Nat.lt_succ_self t, hxw⟩
            · exact ⟨by omega, huw⟩
        have hx_not : x ∉ pastNbrs t w := fun h ↦ Nat.lt_irrefl t (Finset.mem_filter.mp h).2.1
        have hCand_eq : Cand (t + 1) (Function.update φ x y₀) w =
            (Cand t φ w).filter fun z ↦ F.Adj y₀ z := by
          ext z; simp only [Cand, hpast_ins, Finset.mem_filter, Finset.mem_insert]
          refine ⟨fun ⟨hzU, hz⟩ ↦ ⟨⟨hzU, fun u hu ↦ by
            simpa [hupd_past u hu] using hz u (Or.inr hu)⟩, ?_⟩,
            fun ⟨⟨hzU, hz_old⟩, hzy⟩ ↦ ⟨hzU, fun u hu ↦ ?_⟩⟩
          · have hz' := hz x (Or.inl rfl); rwa [Function.update_self] at hz'
          · rcases hu with rfl | hu <;> [rw [Function.update_self]; rw [hupd_past u hu]] <;>
              [exact hzy; exact hz_old u hu]
        rw [hCand_eq, hpast_ins, Finset.card_insert_of_notMem hx_not, pow_succ, mul_assoc]
        have hnot_bad := hy₀_not_bad w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hxw⟩)
        dsimp only [badDeg] at hnot_bad
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hw, hxw⟩ h, Finset.mem_filter] at hnot_bad
        push Not at hnot_bad
        calc (ρ / 2) ^ #(pastNbrs t w) * ((ρ / 2) * (m : ℝ))
            = (ρ / 2) * ((ρ / 2) ^ #(pastNbrs t w) * (m : ℝ)) := by ring
          _ ≤ (ρ / 2) * (#(Cand t φ w) : ℝ) :=
              mul_le_mul_of_nonneg_left (hCand w (by omega)) hρ_half_pos.le
          _ ≤ (#((Cand t φ w).filter fun z ↦ F.Adj y₀ z) : ℝ) := hnot_bad hy₀_U
      · have hpast_eq : pastNbrs (t + 1) w = pastNbrs t w := by
          ext u; simp only [pastNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hu, huw⟩ ↦ ⟨?_, huw⟩, fun ⟨hu, huw⟩ ↦ ⟨by omega, huw⟩⟩
          have hux : u ≠ x := by rintro rfl; exact hxw huw
          have : u.1 ≠ t := fun h ↦ hux (Fin.ext h); omega
        have hCand_eq : Cand (t + 1) (Function.update φ x y₀) w = Cand t φ w := by
          ext z; simp only [Cand, hpast_eq, Finset.mem_filter]
          exact and_congr_right fun _ ↦ forall₂_congr fun u hu ↦ by rw [hupd_past u hu]
        rw [hCand_eq, hpast_eq]; exact hCand w (by omega)
  have hbuild : ∀ t ≤ n, ∃ φ : Fin n → V,
      (∀ u : Fin n, u.1 < t → φ u ∈ U (target u)) ∧
      (∀ u v : Fin n, u.1 < t → v.1 < t → u ≠ v → φ u ≠ φ v) ∧
      (∀ u v : Fin n, u.1 < t → v.1 < t → H.Adj u v → F.Adj (φ u) (φ v)) ∧
      (∀ w : Fin n, t ≤ w.1 → (ρ / 2) ^ #(pastNbrs t w) * (m : ℝ) ≤ (#(Cand t φ w) : ℝ)) := by
    intro t ht; induction t with
    | zero =>
      rcases eq_or_ne n 0 with rfl | hn0
      · exact ⟨Fin.elim0, fun u ↦ u.elim0, fun u ↦ u.elim0, fun u ↦ u.elim0, fun w ↦ w.elim0⟩
      · obtain ⟨v₀, _⟩ := Finset.card_pos.mp
          (by rw [hcardU (target ⟨0, Nat.pos_of_ne_zero hn0⟩)]; exact Nat.cast_pos.mp hm_pos)
        refine ⟨fun _ ↦ v₀, fun _ h ↦ absurd h (Nat.not_lt_zero _),
          fun _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
          fun w _ ↦ ?_⟩
        have hpast0 : pastNbrs 0 w = ∅ := by ext u; simp [pastNbrs]
        have hCand0 : Cand 0 (fun _ ↦ v₀) w = U (target w) := by ext z; simp [Cand, hpast0]
        rw [hpast0, hCand0, Finset.card_empty, pow_zero, one_mul, hcardU (target w)]
    | succ t ih =>
      obtain ⟨φ, hU, hInj, hAdj, hCand⟩ := ih (by omega)
      exact hinv_good t φ hU hInj hAdj hCand ht
  obtain ⟨φ, _, hInj, hAdj, _⟩ := hbuild n le_rfl
  exact ⟨⟨⟨φ, fun {u v} huv ↦ hAdj u v u.isLt v.isLt huv⟩,
    fun u v h ↦ by_contra fun hne ↦ hInj u v u.isLt v.isLt hne h⟩⟩

/-- **Deterministic Blow-Up Embedding Lemma** (`main.tex:594–598`): if `H : SimpleGraph W`
(`Finite W`) has maximum degree at most `Δ` and `H ⊑ T ⊠ K_s`, and `F` is a blow-up of
`T ⊠ K_{Δ + 1}` with disjoint parts `U (i, c)` of equal size `m` whose adjacent pairs are
`(ε, ρ, 1)`-lower-dense with `0 < ρ ≤ 1`, `0 < ε ≤ ρ / 2`, `Δ * ε < (ρ / 2) ^ Δ / 2`, and
`s < (ρ / 2) ^ Δ / 2 * m`, then `H ⊑ F`. -/
theorem isContained_of_isLowerDensePair_blowup
    {I W V : Type*} [Finite W] {Δ s m : ℕ}
    {T : SimpleGraph I} {H : SimpleGraph W} {F : SimpleGraph V} [DecidableRel F.Adj]
    (hdeg : ∀ v : W, (H.neighborSet v).ncard ≤ Δ)
    (hHS : H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s))
    (U : I × Fin (Δ + 1) → Finset V)
    (hdisj : Pairwise fun a b ↦ Disjoint (U a) (U b)) (hcardU : ∀ a, #(U a) = m)
    {ε ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε)
    (hε_bnd : (Δ : ℝ) * ε < (ρ / 2) ^ Δ / 2) (hm_bnd : (s : ℝ) < (ρ / 2) ^ Δ / 2 * (m : ℝ))
    (hε_ρ : ε ≤ ρ / 2)
    (hF_ld : ∀ ⦃a b : I × Fin (Δ + 1)⦄,
      (T ⊠ SimpleGraph.completeGraph (Fin (Δ + 1))).Adj a b →
        F.IsLowerDensePair ε ρ 1 (U a) (U b)) : H ⊑ F := by
  classical
  cases nonempty_fintype W
  let e := Fintype.equivFin W
  let iso := comapEquivIso H e
  exact iso.isContained.trans (isContained_of_isLowerDensePair_blowup_fin
    (comapEquivIso_ncard_le e hdeg) (iso.symm.isContained.trans hHS)
    U hdisj hcardU hρ0 hρ1 hε0 hε_bnd hm_bnd hε_ρ hF_ld)

private lemma ncard_edgeSet_strongProd_completeGraph_le {N C : ℕ}
    (R : SimpleGraph (Fin N)) (hdeg : ∀ v : Fin N, (R.neighborSet v).ncard ≤ C) (m : ℕ) :
    (R ⊠ SimpleGraph.completeGraph (Fin m)).edgeSet.ncard ≤ (N * C + N) * m ^ 2 := by
  let G := R ⊠ SimpleGraph.completeGraph (Fin m)
  have h2 := ncard_edgeSet_le_mul_of_ncard_neighborSet_le G
    (fun p ↦ ncard_neighborSet_strongProd_completeGraph_le hdeg p)
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
  have hle : 2 * G.edgeSet.ncard ≤ 2 * ((N * C + N) * m ^ 2) := by
    calc 2 * G.edgeSet.ncard ≤ (N * m) * ((C + 1) * m) := h2
      _ = (N * C + N) * m ^ 2 := by ring
      _ ≤ 2 * ((N * C + N) * m ^ 2) := Nat.le_mul_of_pos_left _ zero_lt_two
  dsimp only [G] at hle; omega

/-- **Lemma 3.4 (`\label{lem:smallblowupsizeramsey}`, `main.tex:571–573, 587–598`)** (host graph
form): for every `k ≥ 1`, `Δ ≥ 1`, `d ≥ 1`, there exists `C_e ≥ 1` such that for every `τ ≥ 1`,
`s ≥ 1`, tree `T : SimpleGraph (Fin τ)` with `(∀ u, (T.neighborSet u).ncard ≤ d)`, and finite
graph `H : SimpleGraph V` with `(∀ v, (H.neighborSet v).ncard ≤ Δ)` and
`H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s)`, there exists a host graph `Γ` on `Fin N` with
`Γ.edgeSet.ncard ≤ C_e * τ * s ^ 2` and `Γ.IsEdgeRamsey (fun _ : Fin k ↦ H)`. -/
theorem exists_ramsey_host_of_isContained_tree_strongProd.{u}
    (k Δ d : ℕ) (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) :
    ∃ C_e : ℕ, 1 ≤ C_e ∧
      ∀ {τ s : ℕ}, 1 ≤ τ → 1 ≤ s →
        ∀ (T : SimpleGraph (Fin τ)), T.IsTree → (∀ u : Fin τ, (T.neighborSet u).ncard ≤ d) →
        ∀ {V : Type u} [Finite V] (H : SimpleGraph V),
          (∀ v : V, (H.neighborSet v).ncard ≤ Δ) →
          H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) →
          ∃ (N : ℕ) (Γ : SimpleGraph (Fin N)),
            Γ.edgeSet.ncard ≤ C_e * τ * s ^ 2 ∧ Γ.IsEdgeRamsey (fun _ : Fin k ↦ H) := by
  let ρ : ℝ := 1 / (2 * (k : ℝ))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; rw [div_le_one (by positivity)]; linarith
  let ε : ℝ := min (ρ / 2) ((ρ / 2) ^ Δ / (4 * (Δ : ℝ)))
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hε0 : 0 < ε := by positivity
  have hε_ρ : ε ≤ ρ / 2 := min_le_left _ _
  have hε_bnd : (Δ : ℝ) * ε < (ρ / 2) ^ Δ / 2 := by
    have h2 : (Δ : ℝ) * ε ≤ (Δ : ℝ) * ((ρ / 2) ^ Δ / (4 * (Δ : ℝ))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hΔ_pos_R.le
    have h3 : (Δ : ℝ) * ((ρ / 2) ^ Δ / (4 * (Δ : ℝ))) = (ρ / 2) ^ Δ / 4 := by
      field_simp [hΔ_pos_R.ne']
    linarith [show 0 < (ρ / 2) ^ Δ by positivity]
  obtain ⟨C_R, hCR, hhost⟩ := exists_host_graph_bounded_treewidth.{0} k ((d + 1) * (Δ + 1))
    (2 * Δ + 1) hk (by nlinarith) (by omega)
  obtain ⟨M, lam, hM, hlam0, _, N₀, hN₀, hreg⟩ :=
    exists_regularity_in_colored_blowup_mul.{0} hk C_R hε0
  let C' : ℕ := max N₀ (⌈3 / ((ρ / 2) ^ Δ)⌉₊ + 1)
  have hC'_N₀ : N₀ ≤ C' := le_max_left _ _
  have hC'_1 : 1 ≤ C' := hN₀.trans hC'_N₀
  let C_e : ℕ := C_R * (Δ + 1) * (C_R + 1) * (M * C') ^ 2 + 1
  refine ⟨C_e, by omega, fun {τ s} hτ hs T hT hTdeg {V} _ H hHdeg hHS ↦ ?_⟩
  obtain ⟨N_R, R, hNR, hRdeg, _, _, hRcopy, _⟩ := hhost (τ * (Δ + 1))
  let m_block : ℕ := M * C' * s
  have hm_block_pos : 1 ≤ m_block := Nat.mul_pos (Nat.mul_pos hM hC'_1) hs
  let G : SimpleGraph (Fin N_R × Fin m_block) := R ⊠ SimpleGraph.completeGraph (Fin m_block)
  let eG : Fin N_R × Fin m_block ≃ Fin (N_R * m_block) := finProdFinEquiv
  let hGiso := comapEquivIso G eG
  refine ⟨N_R * m_block, G.comap eG.symm, ?_, ?_⟩
  · have hedgeG : G.edgeSet.ncard ≤ C_e * τ * s ^ 2 := by
      have h1 := ncard_edgeSet_strongProd_completeGraph_le R hRdeg m_block
      have hN_bound : N_R * C_R + N_R ≤ C_R * (τ * (Δ + 1)) * (C_R + 1) :=
        (show N_R * C_R + N_R = N_R * (C_R + 1) by ring) ▸ Nat.mul_le_mul_right _ hNR
      have h2 : (N_R * C_R + N_R) * m_block ^ 2 ≤
          C_R * (Δ + 1) * (C_R + 1) * (M * C') ^ 2 * τ * s ^ 2 :=
        (Nat.mul_le_mul_right _ hN_bound).trans_eq (by dsimp only [m_block]; ring)
      have h3 : C_R * (Δ + 1) * (C_R + 1) * (M * C') ^ 2 * τ * s ^ 2 ≤ C_e * τ * s ^ 2 := by
        dsimp only [C_e]; nlinarith [Nat.zero_le (τ * s ^ 2)]
      exact h1.trans (h2.trans h3)
    exact (Iso.ncard_edgeSet_eq'' hGiso) ▸ hedgeG
  · rw [SimpleGraph.isEdgeRamsey_iff]
    intro C_Γ
    classical
    let C_G : G.EdgeLabeling (Fin k) := C_Γ.pullback hGiso.toHom
    let part : Fin N_R → Finset (Fin N_R × Fin m_block) := fun x ↦
      (Finset.univ : Finset (Fin m_block)).map ⟨fun z ↦ (x, z), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
    have hdisj : Pairwise fun x y ↦ Disjoint (part x) (part y) := fun x y hne ↦ by
      dsimp only; rw [Finset.disjoint_left]; rintro ⟨x', z⟩ hx hy
      obtain ⟨a, _, hx_eq⟩ := Finset.mem_map.mp hx
      obtain ⟨b, _, hy_eq⟩ := Finset.mem_map.mp hy
      exact hne ((congrArg Prod.fst hx_eq).trans (congrArg Prod.fst hy_eq).symm)
    have hcard : ∀ x : Fin N_R, #(part x) = M * (C' * s) := fun x ↦ by
      simp [part, m_block, mul_assoc]
    have hN₀_le : N₀ ≤ M * (C' * s) := hC'_N₀.trans (le_trans
      (by simpa using Nat.mul_le_mul_right C' hM) (Nat.mul_le_mul_left (M * C') hs |>.trans_eq
        (mul_assoc M C' s)))
    have hG_unif : ∀ ⦃x y : Fin N_R⦄, R.Adj x y →
        G.IsBipartiteSparseUniform lam 1 (part x) (part y) := fun x y hxy ↦ by
      refine isBipartiteSparseUniform_one_of_all_adj hlam0
        ⟨(x, ⟨0, hm_block_pos⟩), Finset.mem_map.mpr ⟨⟨0, hm_block_pos⟩, Finset.mem_univ _, rfl⟩⟩
        ⟨(y, ⟨0, hm_block_pos⟩), Finset.mem_map.mpr ⟨⟨0, hm_block_pos⟩, Finset.mem_univ _, rfl⟩⟩
        ?_
      rintro ⟨x', a⟩ ha ⟨y', b⟩ hb
      obtain ⟨_, _, ha_eq⟩ := Finset.mem_map.mp ha
      obtain ⟨_, _, hb_eq⟩ := Finset.mem_map.mp hb
      have hx' : x' = x := (congrArg Prod.fst ha_eq).symm
      have hy' : y' = y := (congrArg Prod.fst hb_eq).symm
      rw [SimpleGraph.strongProd_adj]
      refine ⟨fun h ↦ R.ne_of_adj hxy (hx'.symm.trans ((congrArg Prod.fst h).trans hy')),
        Or.inr (hx'.symm ▸ hy'.symm ▸ hxy), ?_⟩
      by_cases hab : a = b <;> [exact Or.inl hab; exact Or.inr (by simpa using hab)]
    obtain ⟨φ, U, hU_sub, hU_card, _, _, hU_ld⟩ :=
      hreg R hRdeg G part hdisj hN₀_le hcard zero_lt_one le_rfl hG_unif C_G
    obtain ⟨col, hcol_copy⟩ := hRcopy φ
    let F_prod := T ⊠ SimpleGraph.completeGraph (Fin (Δ + 1))
    have hF_card : Nat.card (Fin τ × Fin (Δ + 1)) ≤ τ * (Δ + 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    obtain ⟨f_R⟩ := hcol_copy F_prod hF_card
      (fun a ↦ ncard_neighborSet_strongProd_completeGraph_le hTdeg a)
      (treewidth_strongProd_completeGraph_fin_add_one_le hT Δ)
    have hm_bnd : (s : ℝ) < (ρ / 2) ^ Δ / 2 * ((C' * s : ℕ) : ℝ) := by
      have hceil : 3 / ((ρ / 2) ^ Δ) ≤ ((C' - 1 : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      have hpow_pos : 0 < (ρ / 2) ^ Δ := by positivity
      have h2 := (div_le_iff₀ hpow_pos).mp hceil
      have hC'eq : ((C' - 1 : ℕ) : ℝ) + 1 = (C' : ℝ) := by
        rw [Nat.cast_sub hC'_1, Nat.cast_one]; ring
      have h4 : (1 : ℝ) < (ρ / 2) ^ Δ / 2 * (C' : ℝ) := by nlinarith
      calc (s : ℝ) = 1 * (s : ℝ) := (one_mul _).symm
        _ < ((ρ / 2) ^ Δ / 2 * (C' : ℝ)) * (s : ℝ) :=
            mul_lt_mul_of_pos_right h4 (by exact_mod_cast hs)
        _ = (ρ / 2) ^ Δ / 2 * ((C' * s : ℕ) : ℝ) := by push_cast; ring
    have hF_ld : ∀ ⦃a b : Fin τ × Fin (Δ + 1)⦄, F_prod.Adj a b →
        (C_G.labelGraph col).IsLowerDensePair ε ρ 1 (U (f_R a)) (U (f_R b)) := fun a b hab ↦ by
      have hφ_adj := f_R.toHom.map_adj hab
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj] at hφ_adj
      have hcol : φ.get (f_R.toHom a) (f_R.toHom b) hφ_adj.1 = col := hφ_adj.2
      have hld := hU_ld hφ_adj.1
      change (C_G.labelGraph (φ.get (f_R.toHom a) (f_R.toHom b) hφ_adj.1)).IsLowerDensePair
        ε ρ 1 (U (f_R a)) (U (f_R b)) at hld
      rw [hcol] at hld
      exact hld
    have hH_CG : H ⊑ C_G.labelGraph col :=
      isContained_of_isLowerDensePair_blowup hHdeg hHS (fun a ↦ U (f_R a))
        (fun a b hab ↦ Disjoint.mono (hU_sub (f_R a)) (hU_sub (f_R b))
          (hdisj (f_R.injective.ne hab)))
        (fun a ↦ hU_card (f_R a)) hρ0 hρ1 hε0 hε_bnd hm_bnd hε_ρ hF_ld
    have hlabel_le : C_G.labelGraph col ≤ (C_Γ.labelGraph col).comap hGiso.toHom := by
      intro x y hxy
      rw [SimpleGraph.EdgeLabeling.labelGraph_adj] at hxy
      rw [SimpleGraph.comap_adj, SimpleGraph.EdgeLabeling.labelGraph_adj]
      refine ⟨hGiso.map_adj_iff.mpr hxy.1, ?_⟩
      simpa [C_G, SimpleGraph.EdgeLabeling.pullback_apply, SimpleGraph.Hom.mapEdgeSet] using hxy.2
    exact ⟨col, (hH_CG.mono_right hlabel_le).trans
      ⟨⟨⟨hGiso.toEquiv, fun h ↦ h⟩, hGiso.injective⟩⟩⟩

/-- **Lemma 3.4 (`\label{lem:smallblowupsizeramsey}`, `main.tex:571–573`)**: for every positive
`k, Δ, d`, there exists `C_e ≥ 1` such that for every `τ ≥ 1`, `s ≥ 1`, tree
`T : SimpleGraph (Fin τ)` with `(∀ u, (T.neighborSet u).ncard ≤ d)`, and finite graph
`H : SimpleGraph V` with `(∀ v, (H.neighborSet v).ncard ≤ Δ)` and
`H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s)`,
`SimpleGraph.diagSizeRamseyNumber k H ≤ C_e * τ * s ^ 2`. -/
theorem diagSizeRamseyNumber_le_of_isContained_tree_strongProd.{u}
    (k Δ d : ℕ) (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) :
    ∃ C_e : ℕ, 1 ≤ C_e ∧
      ∀ {τ s : ℕ}, 1 ≤ τ → 1 ≤ s →
        ∀ (T : SimpleGraph (Fin τ)), T.IsTree → (∀ u : Fin τ, (T.neighborSet u).ncard ≤ d) →
        ∀ {V : Type u} [Finite V] (H : SimpleGraph V),
          (∀ v : V, (H.neighborSet v).ncard ≤ Δ) →
          H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) →
          SimpleGraph.diagSizeRamseyNumber k H ≤ C_e * τ * s ^ 2 := by
  obtain ⟨C_e, hCe, hhost⟩ := exists_ramsey_host_of_isContained_tree_strongProd.{u} k Δ d hk hΔ hd
  exact ⟨C_e, hCe, fun {τ s} hτ hs T hT hTdeg {V} _ H hHdeg hHS ↦
    let ⟨_, _, hedge, hram⟩ := hhost hτ hs T hT hTdeg H hHdeg hHS
    (SimpleGraph.diagSizeRamseyNumber_le_ncard_edgeSet hram).trans hedge⟩

/-- `T.degree ≤ d` formulation of `diagSizeRamseyNumber_le_of_isContained_tree_strongProd` matching
`main.tex:571–573` directly. -/
theorem diagSizeRamseyNumber_le_of_isContained_tree_strongProd_degree.{u}
    (k Δ d : ℕ) (hk : 1 ≤ k) (hΔ : 1 ≤ Δ) (hd : 1 ≤ d) :
    ∃ C_e : ℕ, 1 ≤ C_e ∧
      ∀ {τ s : ℕ}, 1 ≤ τ → 1 ≤ s →
        ∀ (T : SimpleGraph (Fin τ)) [DecidableRel T.Adj], T.IsTree →
        (∀ u : Fin τ, T.degree u ≤ d) →
        ∀ {V : Type u} [Finite V] (H : SimpleGraph V),
          (∀ v : V, (H.neighborSet v).ncard ≤ Δ) →
          H ⊑ T ⊠ SimpleGraph.completeGraph (Fin s) →
          SimpleGraph.diagSizeRamseyNumber k H ≤ C_e * τ * s ^ 2 := by
  obtain ⟨C_e, hCe, hmain⟩ :=
    diagSizeRamseyNumber_le_of_isContained_tree_strongProd.{u} k Δ d hk hΔ hd
  exact ⟨C_e, hCe, fun {τ s} hτ hs T _ hT hTdeg {V} _ H hHdeg hHS ↦
    hmain hτ hs T hT (fun u ↦ (T.ncard_neighborSet u).symm ▸ hTdeg u) H hHdeg hHS⟩

end SmallBlowupSizeRamsey

end Papers.arxiv_2307_12028
