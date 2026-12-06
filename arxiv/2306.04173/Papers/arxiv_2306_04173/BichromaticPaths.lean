module

/- Source paper attribution (adapted work):
   Adapted from: Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   "Local version of Vizing's theorem for multi-graphs", arXiv:2306.04173v2,
   https://arxiv.org/abs/2306.04173 (J. Graph Theory, https://doi.org/10.1002/jgt.23155).
   Copyright (c) 2023-2024 Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2306_04173.Defs

/-!
# Maximal Bichromatic Paths and Kempe Components

Maximal $(\alpha_0, \beta_0)$-bichromatic paths $P_\phi(x, \alpha_0, \beta_0)$, their vertex
sequences, endpoints, alternating link/colour properties, vertex distinctness, endpoint colour
maximality, and Kempe-component separation lemmas for Section 2 of Clinton T. Conley, Jan Grebík,
and Oleg Pikhurko, *"Local version of Vizing's theorem for multi-graphs"* (`arXiv:2306.04173v2`).

## Main declarations

- `Papers.arxiv_2306_04173.bichromaticPath`,
  `Papers.arxiv_2306_04173.bichromaticPathVerts`,
  `Papers.arxiv_2306_04173.bichromaticPathEnd`: edge sequence, vertex sequence, and final
  vertex of the maximal $(\alpha_0, \beta_0)$-bichromatic path starting at `x`.
- `Papers.arxiv_2306_04173.bichromaticPath_eq_nil_iff`,
  `Papers.arxiv_2306_04173.bichromaticPath_isLink_and_color`,
  `Papers.arxiv_2306_04173.bichromaticPathVerts_nodup`,
  `Papers.arxiv_2306_04173.bichromaticPath_existsUnique_shared_vertex`,
  `Papers.arxiv_2306_04173.bichromaticPathEnd_isColorMissing`: structural properties and
  maximality at the final vertex.
- `Papers.arxiv_2306_04173.reachable_kempeSimpleGraph_of_mem_bichromaticPathVerts`,
  `Papers.arxiv_2306_04173.reachable_kempeSimpleGraph_bichromaticPathEnd`,
  `Papers.arxiv_2306_04173.not_mem_and_not_reachable_bichromaticPathVerts`,
  `Papers.arxiv_2306_04173.not_bichromaticPathEnd_eq_both`: Kempe-component reachability,
  separation, and the three-endpoints lemma.
-/

public section

namespace Papers.arxiv_2306_04173

open Finset Set
open scoped Graph

section BichromaticPaths

variable {α β : Type*} {G : Graph α β}

private theorem kempe_deg_le_two {ϕ : E(G) → Option ℕ+} (hϕ : IsProperPartialColoring G ϕ)
    (α₀ β₀ : ℕ+) (z w₁ w₂ w₃ : α) (h₁ : (kempeSimpleGraph G ϕ α₀ β₀).Adj z w₁)
    (h₂ : (kempeSimpleGraph G ϕ α₀ β₀).Adj z w₂)
    (h₃ : (kempeSimpleGraph G ϕ α₀ β₀).Adj z w₃) : w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃ := by
  rw [kempeSimpleGraph_adj] at h₁ h₂ h₃; rw [isProperPartialColoring_iff] at hϕ
  obtain ⟨_, e₁, hl₁, hc₁⟩ := h₁; obtain ⟨_, e₂, hl₂, hc₂⟩ := h₂; obtain ⟨_, e₃, hl₃, hc₃⟩ := h₃
  rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2 <;> rcases hc₃ with h3 | h3
  · exact Or.inl (hl₁.right_unique (hϕ hl₁.inc_left hl₂.inc_left h1 h2 ▸ hl₂))
  · exact Or.inl (hl₁.right_unique (hϕ hl₁.inc_left hl₂.inc_left h1 h2 ▸ hl₂))
  · exact Or.inr (Or.inl (hl₁.right_unique (hϕ hl₁.inc_left hl₃.inc_left h1 h3 ▸ hl₃)))
  · exact Or.inr (Or.inr (hl₂.right_unique (hϕ hl₂.inc_left hl₃.inc_left h2 h3 ▸ hl₃)))
  · exact Or.inr (Or.inr (hl₂.right_unique (hϕ hl₂.inc_left hl₃.inc_left h2 h3 ▸ hl₃)))
  · exact Or.inr (Or.inl (hl₁.right_unique (hϕ hl₁.inc_left hl₃.inc_left h1 h3 ▸ hl₃)))
  · exact Or.inl (hl₁.right_unique (hϕ hl₁.inc_left hl₂.inc_left h1 h2 ▸ hl₂))
  · exact Or.inl (hl₁.right_unique (hϕ hl₁.inc_left hl₂.inc_left h1 h2 ▸ hl₂))

private theorem kempe_deg_le_one {ϕ : E(G) → Option ℕ+} (hϕ : IsProperPartialColoring G ϕ)
    {α₀ β₀ : ℕ+} {v : α} (hv : IsColorMissing G ϕ v α₀ ∨ IsColorMissing G ϕ v β₀)
    {w₁ w₂ : α} (h₁ : (kempeSimpleGraph G ϕ α₀ β₀).Adj v w₁)
    (h₂ : (kempeSimpleGraph G ϕ α₀ β₀).Adj v w₂) : w₁ = w₂ := by
  rw [kempeSimpleGraph_adj] at h₁ h₂; rw [isProperPartialColoring_iff] at hϕ
  obtain ⟨_, e₁, hl₁, hc₁⟩ := h₁; obtain ⟨_, e₂, hl₂, hc₂⟩ := h₂
  exact hv.elim
    (fun hα ↦ hl₁.right_unique (hϕ hl₁.inc_left hl₂.inc_left
      (hc₁.resolve_left (isColorMissing_iff.mp hα hl₁.inc_left))
      (hc₂.resolve_left (isColorMissing_iff.mp hα hl₂.inc_left)) ▸ hl₂))
    fun hβ ↦ hl₁.right_unique (hϕ hl₁.inc_left hl₂.inc_left
      (hc₁.resolve_right (isColorMissing_iff.mp hβ hl₁.inc_left))
      (hc₂.resolve_right (isColorMissing_iff.mp hβ hl₂.inc_left)) ▸ hl₂)

private theorem eq_of_path_deg_le_two {H : SimpleGraph α}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {a b : α} (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ∀ {u r : α} (p : H.Walk u a) (q : H.Walk u b),
      p.IsPath → q.IsPath → H.Adj u r → r ∉ p.support → r ∉ q.support → a = b
  | _, _, .nil, .nil, _, _, _, _, _ => rfl
  | u, r, .nil, .cons (v := v) h₂ q', _, _, hr, _, hrq => False.elim <| hrq <| by
    have hvr : v = r := ha v r h₂ hr; subst hvr; rw [SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem u q'.start_mem_support
  | u, r, .cons (v := v) h₁ p', .nil, _, _, hr, hrp, _ => False.elim <| hrp <| by
    have hvr : v = r := hb v r h₁ hr; subst hvr; rw [SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem u p'.start_mem_support
  | u, r, .cons (v := v₁) h₁ p', .cons (v := v₂) h₂ q', hp, hq, hr, hrp, hrq => by
    have hv₁r : r ≠ v₁ := fun h ↦ hrp <| by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem u (h ▸ p'.start_mem_support)
    have hv₂r : r ≠ v₂ := fun h ↦ hrq <| by
      rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem u (h ▸ q'.start_mem_support)
    have hv : v₁ = v₂ := (hdeg2 u r v₁ v₂ hr h₁ h₂).elim (False.elim ∘ hv₁r)
      fun h ↦ h.elim (False.elim ∘ hv₂r) id
    subst hv; exact eq_of_path_deg_le_two hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
      (List.nodup_cons.1 hp.support_nodup).1 (List.nodup_cons.1 hq.support_nodup).1

private theorem not_reach_both_deg_le_two {H : SimpleGraph α}
    (hdeg2 : ∀ z w₁ w₂ w₃, H.Adj z w₁ → H.Adj z w₂ → H.Adj z w₃ → w₁ = w₂ ∨ w₁ = w₃ ∨ w₂ = w₃)
    {x a b : α} (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b)
    (hx : ∀ w₁ w₂, H.Adj x w₁ → H.Adj x w₂ → w₁ = w₂)
    (ha : ∀ w₁ w₂, H.Adj a w₁ → H.Adj a w₂ → w₁ = w₂)
    (hb : ∀ w₁ w₂, H.Adj b w₁ → H.Adj b w₂ → w₁ = w₂) :
    ¬ H.Reachable x a ∨ ¬ H.Reachable x b := by
  by_contra h; push Not at h
  obtain ⟨p, hp⟩ := h.1.exists_isPath; obtain ⟨q, hq⟩ := h.2.exists_isPath
  cases p with
  | nil => exact hxa rfl
  | cons h₁ p' => cases q with
    | nil => exact hxb rfl
    | cons h₂ q' =>
      have hv : _ = _ := hx _ _ h₁ h₂; subst hv
      exact hab (eq_of_path_deg_le_two hdeg2 ha hb p' q' hp.of_cons hq.of_cons h₁.symm
        (List.nodup_cons.1 hp.support_nodup).1 (List.nodup_cons.1 hq.support_nodup).1)

private noncomputable def bichromaticAux (G : Graph α β) (ϕ : E(G) → Option ℕ+) :
    ℕ → α → ℕ+ → ℕ+ → Finset E(G) → List (E(G) × α)
  | 0, _, _, _, _ => []
  | n + 1, u, c, d, seen => by
    classical
    exact if h : ∃ e : E(G), e ∉ seen ∧ G.Inc e.1 u ∧ ϕ e = some c then
      let e := Classical.choose h
      (e, (Classical.choose_spec h).2.1.other) ::
        bichromaticAux G ϕ n (Classical.choose_spec h).2.1.other d c (insert e seen)
    else []

private lemma bichromaticAux_succ (G : Graph α β) (ϕ : E(G) → Option ℕ+)
    (n : ℕ) (u : α) (c d : ℕ+) (seen : Finset E(G)) :
    bichromaticAux G ϕ (n + 1) u c d seen = by
      classical
      exact if h : ∃ e : E(G), e ∉ seen ∧ G.Inc e.1 u ∧ ϕ e = some c then
        let e := Classical.choose h
        (e, (Classical.choose_spec h).2.1.other) ::
          bichromaticAux G ϕ n (Classical.choose_spec h).2.1.other d c (insert e seen)
      else [] := rfl

private lemma bichromaticAux_nodup_edges (G : Graph α β) (ϕ : E(G) → Option ℕ+) :
    ∀ (n : ℕ) (u : α) (c d : ℕ+) (seen : Finset E(G)),
      (∀ e ∈ seen, e ∉ (bichromaticAux G ϕ n u c d seen).map Prod.fst) ∧
        ((bichromaticAux G ϕ n u c d seen).map Prod.fst).Nodup
  | 0, _, _, _, _ => ⟨fun _ _ ↦ by simp [bichromaticAux], by simp [bichromaticAux]⟩
  | n + 1, u, c, d, seen => by
    classical
    rw [bichromaticAux_succ]; split_ifs with h
    · set e := Classical.choose h; set hspec := Classical.choose_spec h
      have ih := bichromaticAux_nodup_edges G ϕ n hspec.2.1.other d c (insert e seen)
      refine ⟨fun f hf hfmap ↦ ?_,
        List.nodup_cons.mpr ⟨ih.1 e (Finset.mem_insert_self _ _), ih.2⟩⟩
      simp only [List.map_cons, List.mem_cons] at hfmap
      exact hfmap.elim (fun hfe ↦ hspec.1 (hfe ▸ hf)) (ih.1 f (Finset.mem_insert_of_mem hf))
    · exact ⟨fun _ _ ↦ by simp, by simp⟩

private lemma bichromaticAux_links_and_colors (G : Graph α β) (ϕ : E(G) → Option ℕ+) :
    ∀ (n : ℕ) (u : α) (c d : ℕ+) (seen : Finset E(G)),
      (∀ s (hs : s < (bichromaticAux G ϕ n u c d seen).length),
        G.IsLink ((bichromaticAux G ϕ n u c d seen)[s]'hs).1.1
          (if s = 0 then u else ((bichromaticAux G ϕ n u c d seen)[s - 1]'(by omega)).2)
          ((bichromaticAux G ϕ n u c d seen)[s]'hs).2 ∧
        ϕ ((bichromaticAux G ϕ n u c d seen)[s]'hs).1 = some (if Even s then c else d)) ∧
      ((bichromaticAux G ϕ n u c d seen).length < n →
        ∀ e : E(G), e ∉ seen → e ∉ (bichromaticAux G ϕ n u c d seen).map Prod.fst →
          G.Inc e.1 (match (bichromaticAux G ϕ n u c d seen).getLast? with
            | none => u | some p => p.2) →
          ϕ e ≠ some (if Even (bichromaticAux G ϕ n u c d seen).length then c else d))
  | 0, _, _, _, _ => ⟨fun _ hs ↦ by simp [bichromaticAux] at hs,
      fun h ↦ by simp [bichromaticAux] at h⟩
  | n + 1, u, c, d, seen => by
    classical
    suffices ∀ L, L = bichromaticAux G ϕ (n + 1) u c d seen →
        (∀ s (hs : s < L.length),
          G.IsLink (L[s]'hs).1.1 (if s = 0 then u else (L[s - 1]'(by omega)).2) (L[s]'hs).2 ∧
          ϕ (L[s]'hs).1 = some (if Even s then c else d)) ∧
        (L.length < n + 1 → ∀ e : E(G), e ∉ seen → e ∉ L.map Prod.fst →
          G.Inc e.1 (match L.getLast? with | none => u | some p => p.2) →
          ϕ e ≠ some (if Even L.length then c else d)) from this _ rfl
    intro L hL; rw [bichromaticAux_succ] at hL; split_ifs at hL with h
    · set e := Classical.choose h; set hspec := Classical.choose_spec h
      set v := hspec.2.1.other; set rest := bichromaticAux G ϕ n v d c (insert e seen)
      have ih := bichromaticAux_links_and_colors G ϕ n v d c (insert e seen)
      rw [hL]; refine ⟨fun s hs ↦ ?_, fun hlt f hfseen hfmap hfinc hfcol ↦ ?_⟩
      · cases s with
        | zero => simpa using ⟨hspec.2.1.isLink_other, hspec.2.2⟩
        | succ k =>
          have hk : k < rest.length := by simpa using hs
          have hcol : (if Even (k + 1) then c else d) = (if Even k then d else c) := by
            by_cases he : Even k <;> simp [Nat.even_add_one, he]
          cases k with
          | zero => simpa [hcol] using ih.1 0 hk
          | succ m => simpa [hcol] using ih.1 (m + 1) hk
      · have hfseen' : f ∉ insert e seen := by
          rw [Finset.mem_insert, not_or]
          exact ⟨fun hfe ↦ hfmap (hfe ▸ List.mem_map_of_mem List.mem_cons_self), hfseen⟩
        have hfinc' : G.Inc f.1 (match rest.getLast? with | none => v | some p => p.2) := by
          cases hrest : rest with
          | nil =>
            have h' : ((e, v) :: rest).getLast? = some (e, v) := by rw [hrest]; rfl
            rw [h'] at hfinc; exact hfinc
          | cons p ps =>
            have hlast : ((e, v) :: rest).getLast? = (p :: ps).getLast? := by
              rw [hrest, List.getLast?_cons_cons]
            rw [hlast, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hfinc
            rw [← hrest, hrest, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]; exact hfinc
        have hcol' : (if Even ((e, v) :: rest).length then c else d) =
            (if Even rest.length then d else c) := by
          change (if Even (rest.length + 1) then c else d) = _
          by_cases he : Even rest.length <;> simp [Nat.even_add_one, he]
        exact ih.2 (by simpa using hlt) f hfseen' (fun hm ↦ hfmap (List.mem_cons_of_mem _ hm))
          hfinc' (hcol' ▸ hfcol)
    · push Not at h; rw [hL]
      exact ⟨fun _ hs ↦ by simp at hs,
        fun _ f hfs _ hfi hfc ↦ h f hfs (by simpa using hfi) (by simpa using hfc)⟩

private lemma alternating_trail_verts_nodup [G.Loopless] {ϕ : E(G) → Option ℕ+}
    (hϕ : IsProperPartialColoring G ϕ) {α₀ β₀ : ℕ+} {x : α} {P : List E(G)} {U : List α}
    (hU_len : U.length = P.length + 1) (hU0 : U[0]'(by omega) = x)
    (hβ : IsColorMissing G ϕ x β₀) (hPnd : P.Nodup)
    (hlinks : ∀ s (hs : s < P.length),
      G.IsLink (P[s]'hs).1 (U[s]'(by omega)) (U[s + 1]'(by omega)))
    (hcols : ∀ s (hs : s < P.length), ϕ (P[s]'hs) = some (if Even s then α₀ else β₀)) :
    U.Nodup := by
  rw [isProperPartialColoring_iff] at hϕ; rw [isColorMissing_iff] at hβ
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab; change U[a]'ha = U[b]'hb at hab
  by_contra hne_ab; have hne_val : a ≠ b := fun h ↦ hne_ab (Fin.ext h)
  wlog hlt : a < b generalizing a b with H
  · exact H b hb a ha hab.symm (Ne.symm hne_ab) (Ne.symm hne_val) (by omega)
  have hb_pred : b - 1 < P.length := by omega
  have hlink_b : G.IsLink (P[b - 1]'hb_pred).1 (U[b - 1]'(by omega)) (U[b]'hb) := by
    have hsub : b - 1 + 1 = b := by omega
    simpa [hsub] using hlinks (b - 1) hb_pred
  have hcol_b := hcols (b - 1) hb_pred
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · have hinc_b : G.Inc (P[b - 1]'hb_pred).1 x := by rw [← hU0, hab]; exact hlink_b.inc_right
    by_cases heven_b : Even (b - 1)
    · simp only [heven_b, ↓reduceIte] at hcol_b; have h0 : 0 < P.length := by omega
      have hidx : b - 1 = 0 := (List.Nodup.getElem_inj_iff hPnd).mp
        (hϕ hinc_b (by rw [← hU0]; exact (hlinks 0 h0).inc_left) hcol_b
          (by simpa using hcols 0 h0))
      have hb1 : b = 1 := by omega
      subst hb1; exact (hlinks 0 h0).ne (hU0 ▸ hab)
    · simp only [heven_b, ↓reduceIte] at hcol_b; exact hβ hinc_b hcol_b
  · have ha_pred : a - 1 < P.length := by omega
    have ha_P : a < P.length := by omega
    have hlink_ap : G.IsLink (P[a - 1]'ha_pred).1 (U[a - 1]'(by omega)) (U[a]'ha) := by
      have hsub : a - 1 + 1 = a := by omega
      simpa [hsub] using hlinks (a - 1) ha_pred
    have hlink_a := hlinks a ha_P; have hinc_bp : G.Inc (P[b - 1]'hb_pred).1 (U[a]'ha) :=
      hab ▸ hlink_b.inc_right
    have hcol_ap := hcols (a - 1) ha_pred; have hcol_a := hcols a ha_P
    have heven_ap : Even (a - 1) ↔ ¬ Even a := by
      have hev : Even (a - 1 + 1) ↔ ¬ Even (a - 1) := Nat.even_add_one
      rw [Nat.sub_add_cancel ha_pos] at hev; exact Iff.symm (not_iff_comm.mp hev.symm)
    have hba (c₀ : ℕ+) (h1 : ϕ (P[b - 1]'hb_pred) = some c₀) (h2 : ϕ (P[a]'ha_P) = some c₀) :
        False := by
      have hidx := (List.Nodup.getElem_inj_iff hPnd).mp (hϕ hinc_bp hlink_a.inc_left h1 h2)
      have hb1 : b = a + 1 := by omega
      subst hb1; exact hlink_a.ne hab
    have hbap (c₀ : ℕ+) (h1 : ϕ (P[b - 1]'hb_pred) = some c₀)
        (h2 : ϕ (P[a - 1]'ha_pred) = some c₀) : False := by
      have := (List.Nodup.getElem_inj_iff hPnd).mp (hϕ hinc_bp hlink_ap.inc_right h1 h2); omega
    by_cases heven_bp : Even (b - 1) <;> by_cases heven_a : Even a
    · exact hba α₀ (by simp [hcol_b, heven_bp]) (by simp [hcol_a, heven_a])
    · exact hbap α₀ (by simp [hcol_b, heven_bp]) (by simp [hcol_ap, heven_ap.mpr heven_a])
    · have ham : ¬ Even (a - 1) := fun h ↦ absurd heven_a (heven_ap.mp h)
      exact hbap β₀ (by simp [hcol_b, heven_bp]) (by simp [hcol_ap, ham])
    · exact hba β₀ (by simp [hcol_b, heven_bp]) (by simp [hcol_a, heven_a])

/-- The edge sequence $P_\phi(x, \alpha_0, \beta_0)$ of the maximal
$(\alpha_0, \beta_0)$-bichromatic path starting at `x`. -/
@[nolint defsWithUnderscore]
noncomputable def bichromaticPath (G : Graph α β) (ϕ : E(G) → Option ℕ+)
    (x : α) (α₀ β₀ : ℕ+) : List E(G) :=
  (bichromaticAux G ϕ (Nat.card E(G) + 1) x α₀ β₀ ∅).map Prod.fst

/-- The vertex sequence traversed by `bichromaticPath G ϕ x α₀ β₀`, starting at `x` with length
`(bichromaticPath G ϕ x α₀ β₀).length + 1`. -/
@[nolint defsWithUnderscore]
noncomputable def bichromaticPathVerts (G : Graph α β) (ϕ : E(G) → Option ℕ+)
    (x : α) (α₀ β₀ : ℕ+) : List α :=
  x :: (bichromaticAux G ϕ (Nat.card E(G) + 1) x α₀ β₀ ∅).map Prod.snd

/-- The vertex list `bichromaticPathVerts G ϕ x α₀ β₀` is nonempty. -/
@[simp]
theorem bichromaticPathVerts_ne_nil (G : Graph α β) (ϕ : E(G) → Option ℕ+)
    (x : α) (α₀ β₀ : ℕ+) : bichromaticPathVerts G ϕ x α₀ β₀ ≠ [] := by
  simp [bichromaticPathVerts]

/-- The final vertex of the maximal $(\alpha_0, \beta_0)$-bichromatic path starting at `x`
(`= x` when empty). -/
@[nolint defsWithUnderscore]
noncomputable def bichromaticPathEnd (G : Graph α β) (ϕ : E(G) → Option ℕ+)
    (x : α) (α₀ β₀ : ℕ+) : α :=
  (bichromaticPathVerts G ϕ x α₀ β₀).getLast (bichromaticPathVerts_ne_nil G ϕ x α₀ β₀)

theorem bichromaticPathEnd_def (G : Graph α β) (ϕ : E(G) → Option ℕ+)
    (x : α) (α₀ β₀ : ℕ+) :
    bichromaticPathEnd G ϕ x α₀ β₀ =
      (bichromaticPathVerts G ϕ x α₀ β₀).getLast
        (bichromaticPathVerts_ne_nil G ϕ x α₀ β₀) := by
  unfold bichromaticPathEnd
  rfl

@[simp]
theorem length_bichromaticPathVerts (ϕ : E(G) → Option ℕ+) (x : α) (α₀ β₀ : ℕ+) :
    (bichromaticPathVerts G ϕ x α₀ β₀).length = (bichromaticPath G ϕ x α₀ β₀).length + 1 := by
  simp [bichromaticPathVerts, bichromaticPath]

@[simp]
theorem bichromaticPathVerts_head (ϕ : E(G) → Option ℕ+) (x : α) (α₀ β₀ : ℕ+) :
    (bichromaticPathVerts G ϕ x α₀ β₀)[0]'(by simp) = x := by
  simp [bichromaticPathVerts]

/-- `bichromaticPath G ϕ x α₀ β₀` has no duplicate edges. -/
theorem bichromaticPath_nodup (ϕ : E(G) → Option ℕ+) (x : α) (α₀ β₀ : ℕ+) :
    (bichromaticPath G ϕ x α₀ β₀).Nodup :=
  (bichromaticAux_nodup_edges G ϕ _ x α₀ β₀ ∅).2

/-- Characterization of emptiness:
`bichromaticPath G ϕ x α₀ β₀ = [] ↔ IsColorMissing G ϕ x α₀`. -/
theorem bichromaticPath_eq_nil_iff (ϕ : E(G) → Option ℕ+) (x : α) (α₀ β₀ : ℕ+) :
    bichromaticPath G ϕ x α₀ β₀ = [] ↔ IsColorMissing G ϕ x α₀ := by
  classical
  rw [bichromaticPath, List.map_eq_nil_iff, bichromaticAux_succ, isColorMissing_iff]
  split_ifs with h
  · simp only [false_iff]; obtain ⟨e, _, hinc, hcol⟩ := h; exact fun hm ↦ hm hinc hcol
  · push Not at h; exact iff_of_true rfl fun e hinc hcol ↦ h e (Finset.notMem_empty e) hinc hcol

/-- When `bichromaticPath G ϕ x α₀ β₀ = []`, `bichromaticPathEnd G ϕ x α₀ β₀ = x`. -/
theorem bichromaticPathEnd_eq_self_of_nil {ϕ : E(G) → Option ℕ+} {x : α} {α₀ β₀ : ℕ+}
    (hnil : bichromaticPath G ϕ x α₀ β₀ = []) : bichromaticPathEnd G ϕ x α₀ β₀ = x := by
  rw [bichromaticPathEnd_def, List.getLast_eq_getElem]
  have h0 : (bichromaticPathVerts G ϕ x α₀ β₀).length - 1 = 0 := by
    rw [length_bichromaticPathVerts, hnil, List.length_nil]
  simp_rw [h0]; exact bichromaticPathVerts_head ϕ x α₀ β₀

/-- Every step `s < (bichromaticPath G ϕ x α₀ β₀).length` links `U[s]` to `U[s + 1]` and has
alternating colour `if Even s then α₀ else β₀`. -/
theorem bichromaticPath_isLink_and_color (ϕ : E(G) → Option ℕ+) (x : α) (α₀ β₀ : ℕ+)
    {s : ℕ} (hs : s < (bichromaticPath G ϕ x α₀ β₀).length) :
    G.IsLink ((bichromaticPath G ϕ x α₀ β₀)[s]'hs).1
      ((bichromaticPathVerts G ϕ x α₀ β₀)[s]'(by simp; omega))
      ((bichromaticPathVerts G ϕ x α₀ β₀)[s + 1]'(by simp; omega)) ∧
    ϕ ((bichromaticPath G ϕ x α₀ β₀)[s]'hs) = some (if Even s then α₀ else β₀) := by
  have haux := (bichromaticAux_links_and_colors G ϕ (Nat.card E(G) + 1) x α₀ β₀ ∅).1 s
    (by simpa [bichromaticPath] using hs)
  cases s with
  | zero => simpa [bichromaticPath, bichromaticPathVerts] using haux
  | succ k => simpa [bichromaticPath, bichromaticPathVerts] using haux

/-- Under `IsProperPartialColoring G ϕ` and `IsColorMissing G ϕ x β₀`, the vertices of
`bichromaticPathVerts G ϕ x α₀ β₀` are pairwise distinct. -/
theorem bichromaticPathVerts_nodup [G.Loopless] {ϕ : E(G) → Option ℕ+}
    (hϕ : IsProperPartialColoring G ϕ) {x : α} (α₀ : ℕ+) {β₀ : ℕ+}
    (hβ : IsColorMissing G ϕ x β₀) : (bichromaticPathVerts G ϕ x α₀ β₀).Nodup :=
  alternating_trail_verts_nodup hϕ (length_bichromaticPathVerts ϕ x α₀ β₀)
    (bichromaticPathVerts_head ϕ x α₀ β₀) hβ (bichromaticPath_nodup ϕ x α₀ β₀)
    (fun _ hs ↦ (bichromaticPath_isLink_and_color ϕ x α₀ β₀ hs).1)
    (fun _ hs ↦ (bichromaticPath_isLink_and_color ϕ x α₀ β₀ hs).2)

/-- Consecutive edges along `bichromaticPath G ϕ x α₀ β₀` share a unique vertex. -/
theorem bichromaticPath_existsUnique_shared_vertex [G.Loopless]
    {ϕ : E(G) → Option ℕ+} (hϕ : IsProperPartialColoring G ϕ) {x : α} (α₀ : ℕ+) {β₀ : ℕ+}
    (hβ : IsColorMissing G ϕ x β₀) {s : ℕ}
    (hs : s + 1 < (bichromaticPath G ϕ x α₀ β₀).length) :
    ∃! w : α, G.Inc ((bichromaticPath G ϕ x α₀ β₀)[s]'(Nat.lt_of_succ_lt hs)).1 w ∧
      G.Inc ((bichromaticPath G ϕ x α₀ β₀)[s + 1]'hs).1 w := by
  let U := bichromaticPathVerts G ϕ x α₀ β₀
  have h1 := (bichromaticPath_isLink_and_color ϕ x α₀ β₀ (Nat.lt_of_succ_lt hs)).1
  have h2 := (bichromaticPath_isLink_and_color ϕ x α₀ β₀ hs).1
  have hU_ne : U[s]'(by simp [U]; omega) ≠ U[s + 2]'(by simp [U]; omega) := fun heq ↦ by
    have := (List.Nodup.getElem_inj_iff (bichromaticPathVerts_nodup hϕ α₀ hβ)).mp heq; omega
  refine ⟨U[s + 1]'(by simp [U]; omega), ⟨h1.inc_right, h2.inc_left⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
  rcases hw1.eq_or_eq_of_isLink h1 with rfl | rfl
  · exact (hw2.eq_or_eq_of_isLink h2).elim id fun h ↦ absurd h hU_ne
  · rfl

/-- Maximality at `bichromaticPathEnd`: the next colour
`if Even (bichromaticPath G ϕ x α₀ β₀).length then α₀ else β₀` is missing at
`bichromaticPathEnd G ϕ x α₀ β₀`. -/
theorem bichromaticPathEnd_isColorMissing [G.Loopless] [Finite E(G)] {ϕ : E(G) → Option ℕ+}
    (hϕ : IsProperPartialColoring G ϕ) {x : α} {α₀ β₀ : ℕ+} (hne : α₀ ≠ β₀)
    (hβ : IsColorMissing G ϕ x β₀) : IsColorMissing G ϕ (bichromaticPathEnd G ϕ x α₀ β₀)
      (if Even (bichromaticPath G ϕ x α₀ β₀).length then α₀ else β₀) := by
  classical
  let _ := Fintype.ofFinite E(G); let L := bichromaticAux G ϕ (Nat.card E(G) + 1) x α₀ β₀ ∅
  have hLnd := (bichromaticAux_nodup_edges G ϕ (Nat.card E(G) + 1) x α₀ β₀ ∅).2
  have hlen_le : L.length ≤ Nat.card E(G) := by
    rw [Nat.card_eq_fintype_card]; simpa [Fintype.card_fin] using Fintype.card_le_of_injective
      (fun i : Fin L.length ↦ (L.map Prod.fst)[i]'(by simp))
      fun _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp hij)
  have hmax := (bichromaticAux_links_and_colors G ϕ (Nat.card E(G) + 1) x α₀ β₀ ∅).2
    (Nat.lt_succ_of_le hlen_le)
  have hlen_eq : (bichromaticPath G ϕ x α₀ β₀).length = L.length := by
    rw [bichromaticPath, List.length_map]
  have hEnd : bichromaticPathEnd G ϕ x α₀ β₀ =
      match L.getLast? with | none => x | some p => p.2 := by
    rw [bichromaticPathEnd_def, List.getLast_eq_getElem]
    cases hL : L with
    | nil =>
      have h0 : (bichromaticPathVerts G ϕ x α₀ β₀).length - 1 = 0 := by
        rw [length_bichromaticPathVerts, hlen_eq, hL]; simp
      simp_rw [h0]; exact bichromaticPathVerts_head ϕ x α₀ β₀
    | cons p ps =>
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil p ps)]; simp only [bichromaticPathVerts]
      have hL' : bichromaticAux G ϕ (Nat.card E(G) + 1) x α₀ β₀ ∅ = p :: ps := hL
      simp only [hL', List.length_cons, List.length_map, Nat.add_sub_cancel, List.getElem_cons_succ,
        List.getElem_map, List.getLast_eq_getElem]
  have hUnd := bichromaticPathVerts_nodup hϕ α₀ hβ
  rw [isColorMissing_iff]; intro e he hcol; rw [hEnd] at he
  by_cases heL : e ∈ L.map Prod.fst
  · obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp heL; simp only [List.length_map] at hs
    have hsP : s < (bichromaticPath G ϕ x α₀ β₀).length := hlen_eq ▸ hs
    have hEnd_eq : (match L.getLast? with | none => x | some p => p.2) =
        (bichromaticPathVerts G ϕ x α₀ β₀)[L.length]'(by
          rw [length_bichromaticPathVerts, hlen_eq]; omega) := by
      rw [← hEnd, bichromaticPathEnd_def, List.getLast_eq_getElem]; congr 1
      rw [length_bichromaticPathVerts, hlen_eq]; omega
    rw [hEnd_eq] at he
    have hidx_eq : s = L.length - 1 ∨ s + 1 = L.length :=
      (he.eq_or_eq_of_isLink (bichromaticPath_isLink_and_color ϕ x α₀ β₀ hsP).1).imp
        (fun hl ↦ by have := (List.Nodup.getElem_inj_iff hUnd).mp hl; omega)
        (fun hr ↦ by have := (List.Nodup.getElem_inj_iff hUnd).mp hr; omega)
    have heven : Even s ↔ ¬ Even L.length := by
      have hs_eq : s = L.length - 1 := by omega
      rw [hs_eq]; have h1 : Even (L.length - 1 + 1) ↔ ¬ Even (L.length - 1) := Nat.even_add_one
      rw [Nat.sub_add_cancel (by omega)] at h1; exact Iff.symm (not_iff_comm.mp h1.symm)
    have hsame := Option.some.inj
      (((bichromaticPath_isLink_and_color ϕ x α₀ β₀ hsP).2 : _).symm.trans hcol)
    rw [hlen_eq] at hsame
    by_cases hev : Even L.length
    · have hns : ¬ Even s := fun h ↦ heven.mp h hev
      simp only [hev, ↓reduceIte, hns] at hsame; exact hne.symm hsame
    · simp only [hev, ↓reduceIte, heven.mpr hev] at hsame; exact hne hsame
  · exact hmax e (Finset.notMem_empty e) heL he (by simpa [bichromaticPath] using hcol)

/-- Every vertex in `bichromaticPathVerts G ϕ y α₀ β₀` is reachable from `y` in
`kempeSimpleGraph G ϕ α₀ β₀`. -/
theorem reachable_kempeSimpleGraph_of_mem_bichromaticPathVerts [G.Loopless]
    (ϕ : E(G) → Option ℕ+) {y : α} {α₀ β₀ : ℕ+} {v : α}
    (hv : v ∈ bichromaticPathVerts G ϕ y α₀ β₀) :
    (kempeSimpleGraph G ϕ α₀ β₀).Reachable y v := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
  suffices ∀ m (hm : m < (bichromaticPathVerts G ϕ y α₀ β₀).length),
      (kempeSimpleGraph G ϕ α₀ β₀).Reachable y ((bichromaticPathVerts G ϕ y α₀ β₀)[m]'hm) from
    this k hk
  intro m; induction m with
  | zero => intro _; rw [bichromaticPathVerts_head]
  | succ m ih =>
    intro hm1; have hm : m < (bichromaticPath G ϕ y α₀ β₀).length := by
      rw [length_bichromaticPathVerts] at hm1; omega
    have hstep := bichromaticPath_isLink_and_color ϕ y α₀ β₀ hm
    exact (ih (by rw [length_bichromaticPathVerts]; omega)).trans (SimpleGraph.Adj.reachable
      (kempeSimpleGraph_adj.mpr ⟨hstep.1.ne, (bichromaticPath G ϕ y α₀ β₀)[m]'hm, hstep.1, by
        rw [hstep.2]; by_cases hev : Even m <;> simp [hev]⟩))

/-- In `kempeSimpleGraph G ϕ α₀ β₀`, `bichromaticPathEnd G ϕ y α₀ β₀` is reachable from `y`. -/
theorem reachable_kempeSimpleGraph_bichromaticPathEnd [G.Loopless]
    (ϕ : E(G) → Option ℕ+) (y : α) (α₀ β₀ : ℕ+) :
    (kempeSimpleGraph G ϕ α₀ β₀).Reachable y (bichromaticPathEnd G ϕ y α₀ β₀) :=
  reachable_kempeSimpleGraph_of_mem_bichromaticPathVerts ϕ
    (List.getLast_mem (bichromaticPathVerts_ne_nil G ϕ y α₀ β₀))

/-- Kempe-component separation: if `bichromaticPathEnd G ϕ y α₀ β₀ ≠ x`, `α₀` is missing at `x`,
and `β₀` is missing at `y` (with `α₀ ≠ β₀`), then `x ∉ bichromaticPathVerts G ϕ y α₀ β₀` and
no vertex of `bichromaticPathVerts G ϕ y α₀ β₀` is reachable from `x` in
`kempeSimpleGraph G ϕ α₀ β₀`. -/
theorem not_mem_and_not_reachable_bichromaticPathVerts [G.Loopless] [Finite E(G)]
    {ϕ : E(G) → Option ℕ+} (hϕ : IsProperPartialColoring G ϕ) {x y : α} {α₀ β₀ : ℕ+}
    (hne : α₀ ≠ β₀) (hα : IsColorMissing G ϕ x α₀) (hβ : IsColorMissing G ϕ y β₀)
    (hend : bichromaticPathEnd G ϕ y α₀ β₀ ≠ x) :
    x ∉ bichromaticPathVerts G ϕ y α₀ β₀ ∧
      ∀ v ∈ bichromaticPathVerts G ϕ y α₀ β₀, ¬ (kempeSimpleGraph G ϕ α₀ β₀).Reachable x v := by
  have hnot_end : ¬ (kempeSimpleGraph G ϕ α₀ β₀).Reachable x (bichromaticPathEnd G ϕ y α₀ β₀) := by
    intro hreach; by_cases hxy : x = y
    · subst hxy; exact hend (bichromaticPathEnd_eq_self_of_nil
        ((bichromaticPath_eq_nil_iff ϕ x α₀ β₀).mpr hα))
    by_cases hyend : y = bichromaticPathEnd G ϕ y α₀ β₀
    · have hPnil : bichromaticPath G ϕ y α₀ β₀ = [] := by
        by_contra hne_nil; have h0 := List.length_pos_of_ne_nil hne_nil
        have heq_vert : (bichromaticPathVerts G ϕ y α₀ β₀)[0]'(by simp) =
            (bichromaticPathVerts G ϕ y α₀ β₀)[(bichromaticPathVerts G ϕ y α₀ β₀).length - 1]'(
              Nat.sub_lt (List.length_pos_of_ne_nil (bichromaticPathVerts_ne_nil G ϕ y α₀ β₀))
                Nat.one_pos) := by
          rw [bichromaticPathVerts_head, ← List.getLast_eq_getElem
            (bichromaticPathVerts_ne_nil G ϕ y α₀ β₀), ← bichromaticPathEnd_def]; exact hyend
        have hidx := (List.Nodup.getElem_inj_iff (bichromaticPathVerts_nodup hϕ α₀ hβ)).mp
          heq_vert
        rw [length_bichromaticPathVerts] at hidx; omega
      have hyα := (bichromaticPath_eq_nil_iff ϕ y α₀ β₀).mp hPnil
      obtain ⟨p, _⟩ :=
        (hyend ▸ hreach.symm : (kempeSimpleGraph G ϕ α₀ β₀).Reachable y x).exists_isPath
      cases p with
      | nil => exact hxy rfl
      | cons hadj _ =>
        obtain ⟨_, _, hlink, hcol⟩ := kempeSimpleGraph_adj.mp hadj
        exact hcol.elim (isColorMissing_iff.mp hyα hlink.inc_left)
          (isColorMissing_iff.mp hβ hlink.inc_left)
    have hend_miss := bichromaticPathEnd_isColorMissing hϕ hne hβ
    have hend_disj : IsColorMissing G ϕ (bichromaticPathEnd G ϕ y α₀ β₀) α₀ ∨
        IsColorMissing G ϕ (bichromaticPathEnd G ϕ y α₀ β₀) β₀ := by
      by_cases hev : Even (bichromaticPath G ϕ y α₀ β₀).length
      · exact Or.inl (by simpa [hev] using hend_miss)
      · exact Or.inr (by simpa [hev] using hend_miss)
    exact (not_reach_both_deg_le_two (kempe_deg_le_two hϕ α₀ β₀) hxy hend.symm hyend
      (fun _ _ ↦ kempe_deg_le_one hϕ (Or.inl hα)) (fun _ _ ↦ kempe_deg_le_one hϕ (Or.inr hβ))
      (fun _ _ ↦ kempe_deg_le_one hϕ hend_disj)).elim
      (fun hn ↦ hn (hreach.trans (reachable_kempeSimpleGraph_bichromaticPathEnd ϕ y α₀ β₀).symm))
      (fun hn ↦ hn hreach)
  have hnot_all : ∀ v ∈ bichromaticPathVerts G ϕ y α₀ β₀,
      ¬ (kempeSimpleGraph G ϕ α₀ β₀).Reachable x v := fun v hv hxv ↦
    hnot_end (hxv.trans ((reachable_kempeSimpleGraph_of_mem_bichromaticPathVerts ϕ hv).symm.trans
      (reachable_kempeSimpleGraph_bichromaticPathEnd ϕ y α₀ β₀)))
  exact ⟨fun hx_mem ↦ hnot_all x hx_mem (SimpleGraph.Reachable.refl x), hnot_all⟩

/-- **Three-endpoints lemma**: if `α₀` is missing at `x` and `β₀` is missing at distinct `y₁ ≠ y₂`
with `x ≠ y₁` and `x ≠ y₂`, then `bichromaticPathEnd G ϕ y₁ α₀ β₀ = x` and
`bichromaticPathEnd G ϕ y₂ α₀ β₀ = x` cannot both hold. -/
theorem not_bichromaticPathEnd_eq_both [G.Loopless] {ϕ : E(G) → Option ℕ+}
    (hϕ : IsProperPartialColoring G ϕ) {x y₁ y₂ : α} {α₀ β₀ : ℕ+}
    (hxy₁ : x ≠ y₁) (hxy₂ : x ≠ y₂) (hy₁₂ : y₁ ≠ y₂) (hα : IsColorMissing G ϕ x α₀)
    (hβ₁ : IsColorMissing G ϕ y₁ β₀) (hβ₂ : IsColorMissing G ϕ y₂ β₀) :
    ¬ (bichromaticPathEnd G ϕ y₁ α₀ β₀ = x ∧ bichromaticPathEnd G ϕ y₂ α₀ β₀ = x) := by
  rintro ⟨hend₁, hend₂⟩
  exact (not_reach_both_deg_le_two (kempe_deg_le_two hϕ α₀ β₀) hxy₁ hxy₂ hy₁₂
    (fun _ _ ↦ kempe_deg_le_one hϕ (Or.inl hα)) (fun _ _ ↦ kempe_deg_le_one hϕ (Or.inr hβ₁))
    (fun _ _ ↦ kempe_deg_le_one hϕ (Or.inr hβ₂))).elim
    (fun hn ↦ hn (hend₁ ▸ reachable_kempeSimpleGraph_bichromaticPathEnd ϕ y₁ α₀ β₀).symm)
    (fun hn ↦ hn (hend₂ ▸ reachable_kempeSimpleGraph_bichromaticPathEnd ϕ y₂ α₀ β₀).symm)

end BichromaticPaths

end Papers.arxiv_2306_04173
