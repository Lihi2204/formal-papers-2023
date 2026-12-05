module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jovial Cheukam-Ngouonou, Ramiz Gindullin,
   Nicolas Beldiceanu, Rémi Douence, Claude-Guy Quimper, "Proving Conjectures Acquired by
   Composing Multiple Biases", arXiv:2312.08990 (v1), https://arxiv.org/abs/2312.08990. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08990.DigraphBounds

/-!
# Sharpness Witness Digraphs (Tables 1–3)

Formalizes all twelve TikZ witness digraphs from Tables 1, 2, and 3 of Section 2 of Cheukam-Ngouonou
et al. (`arXiv:2312.08990v1`), verifying that every vertex is incident to at least one arc,
computing exact component invariants (`v`, `c`, `s`, `\underline{c}`, `\overline{c}`,
`\underline{s}`, `\overline{s}`), verifying the case preconditions, and proving exact sharpness
(equality) of both the simplified case bounds and the full bounds of Conjectures 1, 3, and 4.

## Main declarations

- `HasIncidentArc`
- Table 1 witnesses: `conj1Witness1`–`conj1Witness7`,
  `conj1Witness1_hasIncidentArc`–`conj1Witness7_hasIncidentArc`,
  `conj1Witness1_params`–`conj1Witness7_params`, `conj1Witness1_case`–`conj1Witness7_case`
- Table 2 witnesses: `conj3Witness1`–`conj3Witness2`,
  `conj3Witness1_hasIncidentArc`–`conj3Witness2_hasIncidentArc`,
  `conj3Witness1_params`–`conj3Witness2_params`, `conj3Witness1_case`–`conj3Witness2_case`
- Table 3 witnesses: `conj4Witness1`–`conj4Witness3`,
  `conj4Witness1_hasIncidentArc`–`conj4Witness3_hasIncidentArc`,
  `conj4Witness1_params`–`conj4Witness3_params`, `conj4Witness1_case`–`conj4Witness3_case`

## Source correspondence

- `main.tex`:
  - Incident-arc assumption ("every vertex is adjacent to at least an arc"): `HasIncidentArc`.
  - Table 1 (`\label{tab:conj1}`, Rows 1–7): `conj1Witness1`–`conj1Witness7`.
  - Table 2 (`\label{tab:conj3}`, Rows 1–2): `conj3Witness1`–`conj3Witness2`.
  - Table 3 (`\label{tab:conj4}`, Rows 1–3): `conj4Witness1`–`conj4Witness3`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2312_08990

/-- Every vertex is adjacent to at least one arc (in-arc or out-arc), as assumed in Section 2. -/
def HasIncidentArc {V : Type*} (D : Digraph V) : Prop :=
  ∀ u : V, (∃ w : V, D.Adj u w) ∨ (∃ w : V, D.Adj w u)

/-- Decidability of `HasIncidentArc` on finite digraphs with decidable adjacency. -/
local instance {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    Decidable (HasIncidentArc D) :=
  inferInstanceAs (Decidable (∀ u : V, (∃ w : V, D.Adj u w) ∨ (∃ w : V, D.Adj w u)))

section ComponentEvaluation

private lemma wcc_params_of_next {n k : ℕ} (hk : 0 < k) (D : Digraph (Fin n))
    (f : Fin n → Fin k) (nextW : Fin n → Fin n)
    (hsurj : ∀ j : Fin k, ∃ u : Fin n, f u = j)
    (hadj : ∀ a b : Fin n, D.Adj a b → f a = f b)
    (hstep : ∀ u : Fin n, nextW u = u ∨ D.Adj u (nextW u) ∨ D.Adj (nextW u) u)
    (hreach : ∀ u v : Fin n, f u = f v → ∃ t₁ t₂ : Fin n, nextW^[t₁.1] u = nextW^[t₂.1] v) :
    wccCount D = k ∧
      minWCCSize D =
        (Finset.univ : Finset (Fin k)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          (fun j ↦ (Finset.univ.filter fun u : Fin n ↦ f u = j).card) ∧
      maxWCCSize D =
        (Finset.univ : Finset (Fin k)).sup
          (fun j ↦ (Finset.univ.filter fun u : Fin n ↦ f u = j).card) := by
  classical
  have hstep_wcc : ∀ u : Fin n, D.toWCC u = D.toWCC (nextW u) := by
    intro u
    rcases hstep u with h | h | h
    · rw [h]
    · exact Digraph.toWCC_eq_of_adj h
    · exact (Digraph.toWCC_eq_of_adj h).symm
  have hiter_wcc : ∀ (t : ℕ) (u : Fin n), D.toWCC u = D.toWCC (nextW^[t] u) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro u
      rw [Function.iterate_succ_apply']
      exact (ih u).trans (hstep_wcc _)
  have hwcc_iff : ∀ u v : Fin n, D.toWCC u = D.toWCC v ↔ f u = f v := by
    intro u v
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨p⟩ := Digraph.toWCC_eq_iff_reachable.mp h
      induction p with
      | nil => rfl
      | @cons a b c hab q ih =>
        have hbc := ih (Digraph.toWCC_eq_iff_reachable.mpr ⟨q⟩)
        rcases hab with ⟨-, h | h⟩
        · exact (hadj a b h).trans hbc
        · exact (hadj b a h).symm.trans hbc
    · obtain ⟨t₁, t₂, ht⟩ := hreach u v h
      calc D.toWCC u = D.toWCC (nextW^[t₁.1] u) := hiter_wcc t₁.1 u
        _ = D.toWCC (nextW^[t₂.1] v) := congrArg D.toWCC ht
        _ = D.toWCC v := (hiter_wcc t₂.1 v).symm
  let rep : Fin k → Fin n := fun j ↦ (hsurj j).choose
  have hrep : ∀ j : Fin k, f (rep j) = j := fun j ↦ (hsurj j).choose_spec
  have hrep_inj : Injective fun j : Fin k ↦ D.toWCC (rep j) := by
    intro j₁ j₂ hij
    rw [hwcc_iff, hrep, hrep] at hij
    exact hij
  have hwcc_eq : wccFinset D = Finset.univ.image (fun j : Fin k ↦ D.toWCC (rep j)) := by
    ext W
    simp only [wccFinset_def, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨f u, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨rep j, hj⟩⟩
    rw [← hu, hwcc_iff, hrep]
  have hfiber_card : ∀ j : Fin k,
      (D.toWCC (rep j)).finset.card =
        (Finset.univ.filter fun u : Fin n ↦ f u = j).card := by
    intro j
    congr 1
    ext u
    simp only [Digraph.WCC.mem_finset, hwcc_iff, hrep, Finset.mem_filter, Finset.mem_univ,
      true_and]
  have hne_k : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [wccCount_def, hwcc_eq, Finset.card_image_of_injective _ hrep_inj, Finset.card_univ,
      Fintype.card_fin]
  · simp only [minWCCSize_def, hwcc_eq, Finset.inf'_image, hne_k.image _, ↓reduceDIte]
    exact Finset.inf'_congr hne_k rfl fun j _ ↦ hfiber_card j
  · rw [maxWCCSize_def, hwcc_eq, Finset.sup_image]
    exact Finset.sup_congr rfl fun j _ ↦ hfiber_card j

private lemma scc_params_of_next {n m : ℕ} (hm : 0 < m) (D : Digraph (Fin n))
    (g : Fin n → Fin m) (nextS : Fin n → Fin n)
    (hsurj : ∀ j : Fin m, ∃ u : Fin n, g u = j)
    (hadj : ∀ a b : Fin n, D.Adj a b → g a ≤ g b)
    (hstep : ∀ u : Fin n, nextS u = u ∨ D.Adj u (nextS u))
    (hreach : ∀ u v : Fin n, g u = g v → ∃ t : Fin n, nextS^[t.1] u = v) :
    sccCount D = m ∧
      minSCCSize D =
        (Finset.univ : Finset (Fin m)).inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
          (fun j ↦ (Finset.univ.filter fun u : Fin n ↦ g u = j).card) ∧
      maxSCCSize D =
        (Finset.univ : Finset (Fin m)).sup
          (fun j ↦ (Finset.univ.filter fun u : Fin n ↦ g u = j).card) := by
  classical
  have hstep_rt : ∀ u : Fin n, ReflTransGen D.Adj u (nextS u) := by
    intro u
    rcases hstep u with h | h
    · rw [h]
    · exact ReflTransGen.single h
  have hiter_rt : ∀ (t : ℕ) (u : Fin n), ReflTransGen D.Adj u (nextS^[t] u) := by
    intro t
    induction t with
    | zero => intro _; exact ReflTransGen.refl
    | succ t ih =>
      intro u
      rw [Function.iterate_succ_apply']
      exact (ih u).trans (hstep_rt _)
  have hrt_le : ∀ {u v : Fin n}, ReflTransGen D.Adj u v → g u ≤ g v := by
    intro u v huv
    induction huv with
    | refl => exact le_rfl
    | @tail b c _ hbc ih => exact le_trans ih (hadj b c hbc)
  have hscc_iff : ∀ u v : Fin n, D.toSCC u = D.toSCC v ↔ g u = g v := by
    intro u v
    rw [Digraph.toSCC_eq_iff]
    refine ⟨fun ⟨huv, hvu⟩ ↦ le_antisymm (hrt_le huv) (hrt_le hvu), fun h ↦ ?_⟩
    obtain ⟨t₁, ht₁⟩ := hreach u v h
    obtain ⟨t₂, ht₂⟩ := hreach v u h.symm
    exact ⟨ht₁ ▸ hiter_rt t₁.1 u, ht₂ ▸ hiter_rt t₂.1 v⟩
  let rep : Fin m → Fin n := fun j ↦ (hsurj j).choose
  have hrep : ∀ j : Fin m, g (rep j) = j := fun j ↦ (hsurj j).choose_spec
  have hrep_inj : Injective fun j : Fin m ↦ D.toSCC (rep j) := by
    intro j₁ j₂ hij
    rw [hscc_iff, hrep, hrep] at hij
    exact hij
  have hscc_eq : sccFinset D = Finset.univ.image (fun j : Fin m ↦ D.toSCC (rep j)) := by
    ext C
    simp only [sccFinset_def, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨g u, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨rep j, hj⟩⟩
    rw [← hu, hscc_iff, hrep]
  have hfiber_card : ∀ j : Fin m,
      (D.toSCC (rep j)).finset.card =
        (Finset.univ.filter fun u : Fin n ↦ g u = j).card := by
    intro j
    congr 1
    ext u
    simp only [Digraph.SCC.mem_finset, hscc_iff, hrep, Finset.mem_filter, Finset.mem_univ,
      true_and]
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [sccCount_def, hscc_eq, Finset.card_image_of_injective _ hrep_inj, Finset.card_univ,
      Fintype.card_fin]
  · simp only [minSCCSize_def, hscc_eq, Finset.inf'_image, hne_m.image _, ↓reduceDIte]
    exact Finset.inf'_congr hne_m rfl fun j _ ↦ hfiber_card j
  · rw [maxSCCSize_def, hscc_eq, Finset.sup_image]
    exact Finset.sup_congr rfl fun j _ ↦ hfiber_card j

end ComponentEvaluation

section Table1Witnesses

/-- **Table 1, Row 1 witness**: single vertex `0` with self-loop `0 → 0`
(`v = 1`, `c = 1`, `s = 1`, `\overline{c} = 1`, `\underline{s} = 1`). -/
def conj1Witness1 : Digraph (Fin 1) where
  Adj u v := u = 0 ∧ v = 0

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj1Witness1.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 0))

theorem conj1Witness1_hasIncidentArc : HasIncidentArc conj1Witness1 := by decide

theorem conj1Witness1_params :
    vertexCount (Fin 1) = 1 ∧ wccCount conj1Witness1 = 1 ∧ sccCount conj1Witness1 = 1 ∧
      maxWCCSize conj1Witness1 = 1 ∧ minSCCSize conj1Witness1 = 1 := by
  have hw := wcc_params_of_next (by decide : 0 < 1) conj1Witness1
    (fun _ ↦ 0) (fun u ↦ u) (by decide) (by decide) (by decide) (by decide)
  have hs := scc_params_of_next (by decide : 0 < 1) conj1Witness1
    (fun _ ↦ 0) (fun u ↦ u) (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hw.1, hs.1, hw.2.2, hs.2.1⟩

theorem conj1Witness1_case :
    (conj1Cond1 conj1Witness1 ∧ conj1Cond2 conj1Witness1 ∧ ¬ conj1Cond3 conj1Witness1) ∧
      wccCount conj1Witness1 = vertexCount (Fin 1) / maxWCCSize conj1Witness1 := by
  obtain ⟨hv, hc, _, hmaxc, hmins⟩ := conj1Witness1_params
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [conj1Cond1_def, conj1Cond2_def, conj1Cond3_def, hv, hc, hmaxc, hmins]

/-- **Table 1, Row 2 witness**: two vertices `0, 1` with single directed arc
`0 → 1` (`v = 2`, `c = 1`, `s = 2`, `\overline{c} = 2`, `\underline{s} = 1`). -/
def conj1Witness2 : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj1Witness2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))

theorem conj1Witness2_hasIncidentArc : HasIncidentArc conj1Witness2 := by decide

theorem conj1Witness2_params :
    vertexCount (Fin 2) = 2 ∧ wccCount conj1Witness2 = 1 ∧ sccCount conj1Witness2 = 2 ∧
      maxWCCSize conj1Witness2 = 2 ∧ minSCCSize conj1Witness2 = 1 := by
  have hw := wcc_params_of_next (by decide : 0 < 1) conj1Witness2
    (fun _ ↦ 0) (fun u ↦ if u = 0 then 1 else 0) (by decide) (by decide) (by decide) (by decide)
  have hs := scc_params_of_next (by decide : 0 < 2) conj1Witness2
    (fun u ↦ u) (fun u ↦ u) (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hw.1, hs.1, hw.2.2, hs.2.1⟩

theorem conj1Witness2_case :
    (conj1Cond1 conj1Witness2 ∧ ¬ conj1Cond2 conj1Witness2 ∧ conj1Cond3 conj1Witness2) ∧
      wccCount conj1Witness2 = vertexCount (Fin 2) / maxWCCSize conj1Witness2 := by
  obtain ⟨hv, hc, _, hmaxc, hmins⟩ := conj1Witness2_params
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [conj1Cond1_def, conj1Cond2_def, conj1Cond3_def, hv, hc, hmaxc, hmins]

/-- **Table 1, Row 3 witness**: disjoint union of one directed 3-cycle
`(0, 1, 2)` and three directed 2-cycles `(3, 4)`, `(5, 6)`, `(7, 8)`
(`v = 9`, `c = 4`, `s = 4`, `\overline{c} = 3`, `\underline{s} = 2`). -/
def conj1Witness3 : Digraph (Fin 9) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 5) ∨
    (u = 7 ∧ v = 8) ∨ (u = 8 ∧ v = 7)

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj1Witness3.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def compIdxW3 : Fin 9 → Fin 4
  | 0 | 1 | 2 => 0
  | 3 | 4 => 1
  | 5 | 6 => 2
  | 7 | 8 => 3

private def nextW3 : Fin 9 → Fin 9
  | 0 => 1 | 1 => 2 | 2 => 0
  | 3 => 4 | 4 => 3
  | 5 => 6 | 6 => 5
  | 7 => 8 | 8 => 7

theorem conj1Witness3_hasIncidentArc : HasIncidentArc conj1Witness3 := by decide

theorem conj1Witness3_params :
    vertexCount (Fin 9) = 9 ∧ wccCount conj1Witness3 = 4 ∧ sccCount conj1Witness3 = 4 ∧
      maxWCCSize conj1Witness3 = 3 ∧ minSCCSize conj1Witness3 = 2 := by
  have hw := wcc_params_of_next (by decide : 0 < 4) conj1Witness3
    compIdxW3 nextW3 (by decide) (by decide) (by decide) (by decide)
  have hs := scc_params_of_next (by decide : 0 < 4) conj1Witness3
    compIdxW3 nextW3 (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hw.1, hs.1, hw.2.2, hs.2.1⟩

theorem conj1Witness3_case :
    (conj1Cond1 conj1Witness3 ∧ ¬ conj1Cond2 conj1Witness3 ∧ ¬ conj1Cond3 conj1Witness3) ∧
      wccCount conj1Witness3 = vertexCount (Fin 9) / maxWCCSize conj1Witness3 + 1 := by
  obtain ⟨hv, hc, _, hmaxc, hmins⟩ := conj1Witness3_params
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [conj1Cond1_def, conj1Cond2_def, conj1Cond3_def, hv, hc, hmaxc, hmins]

/-- **Table 1, Row 4 witness**: directed arc `0 → 1` plus isolated vertex `2`
with self-loop `2 → 2` (`v = 3`, `c = 2`, `s = 3`, `\overline{c} = 2`, `\underline{s} = 1`). -/
def conj1Witness4 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 2)

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj1Witness4.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def compIdxW4 : Fin 3 → Fin 2
  | 0 | 1 => 0
  | 2 => 1

private def nextW4 : Fin 3 → Fin 3
  | 0 => 1 | 1 => 0 | 2 => 2

theorem conj1Witness4_hasIncidentArc : HasIncidentArc conj1Witness4 := by decide

theorem conj1Witness4_params :
    vertexCount (Fin 3) = 3 ∧ wccCount conj1Witness4 = 2 ∧ sccCount conj1Witness4 = 3 ∧
      maxWCCSize conj1Witness4 = 2 ∧ minSCCSize conj1Witness4 = 1 := by
  have hw := wcc_params_of_next (by decide : 0 < 2) conj1Witness4
    compIdxW4 nextW4 (by decide) (by decide) (by decide) (by decide)
  have hs := scc_params_of_next (by decide : 0 < 3) conj1Witness4
    (fun u ↦ u) (fun u ↦ u) (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hw.1, hs.1, hw.2.2, hs.2.1⟩

theorem conj1Witness4_case :
    (¬ conj1Cond1 conj1Witness4 ∧ conj1Cond2 conj1Witness4 ∧ conj1Cond3 conj1Witness4) ∧
      wccCount conj1Witness4 = vertexCount (Fin 3) / maxWCCSize conj1Witness4 + 1 := by
  obtain ⟨hv, hc, _, hmaxc, hmins⟩ := conj1Witness4_params
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [conj1Cond1_def, conj1Cond2_def, conj1Cond3_def, hv, hc, hmaxc, hmins]

/-- **Table 1, Row 5 witness**: disjoint union of a directed 3-cycle
`(0, 1, 2)` and a directed 2-cycle `(3, 4)`
(`v = 5`, `c = 2`, `s = 2`, `\overline{c} = 3`, `\underline{s} = 2`). -/
def conj1Witness5 : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj1Witness5.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def compIdxW5 : Fin 5 → Fin 2
  | 0 | 1 | 2 => 0
  | 3 | 4 => 1

private def nextW5 : Fin 5 → Fin 5
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | 4 => 3

theorem conj1Witness5_hasIncidentArc : HasIncidentArc conj1Witness5 := by decide

theorem conj1Witness5_params :
    vertexCount (Fin 5) = 5 ∧ wccCount conj1Witness5 = 2 ∧ sccCount conj1Witness5 = 2 ∧
      maxWCCSize conj1Witness5 = 3 ∧ minSCCSize conj1Witness5 = 2 := by
  have hw := wcc_params_of_next (by decide : 0 < 2) conj1Witness5
    compIdxW5 nextW5 (by decide) (by decide) (by decide) (by decide)
  have hs := scc_params_of_next (by decide : 0 < 2) conj1Witness5
    compIdxW5 nextW5 (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hw.1, hs.1, hw.2.2, hs.2.1⟩

theorem conj1Witness5_case :
    (¬ conj1Cond1 conj1Witness5 ∧ conj1Cond2 conj1Witness5 ∧ ¬ conj1Cond3 conj1Witness5) ∧
      wccCount conj1Witness5 = vertexCount (Fin 5) / maxWCCSize conj1Witness5 + 1 := by
  obtain ⟨hv, hc, _, hmaxc, hmins⟩ := conj1Witness5_params
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [conj1Cond1_def, conj1Cond2_def, conj1Cond3_def, hv, hc, hmaxc, hmins]

/-- **Table 1, Row 6 witness**: disjoint union of a directed 2-arc path
`0 → 1 → 2` and a directed 1-arc path `3 → 4`
(`v = 5`, `c = 2`, `s = 5`, `\overline{c} = 3`, `\underline{s} = 1`). -/
def conj1Witness6 : Digraph (Fin 5) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4)

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj1Witness6.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def rootW6 : Fin 5 → Fin 5
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 3

theorem conj1Witness6_hasIncidentArc : HasIncidentArc conj1Witness6 := by decide

theorem conj1Witness6_params :
    vertexCount (Fin 5) = 5 ∧ wccCount conj1Witness6 = 2 ∧ sccCount conj1Witness6 = 5 ∧
      maxWCCSize conj1Witness6 = 3 ∧ minSCCSize conj1Witness6 = 1 := by
  have hw := wcc_params_of_next (by decide : 0 < 2) conj1Witness6
    compIdxW5 rootW6 (by decide) (by decide) (by decide) (by decide)
  have hs := scc_params_of_next (by decide : 0 < 5) conj1Witness6
    (fun u ↦ u) (fun u ↦ u) (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hw.1, hs.1, hw.2.2, hs.2.1⟩

theorem conj1Witness6_case :
    (¬ conj1Cond1 conj1Witness6 ∧ ¬ conj1Cond2 conj1Witness6 ∧ conj1Cond3 conj1Witness6) ∧
      wccCount conj1Witness6 = vertexCount (Fin 5) / maxWCCSize conj1Witness6 + 1 := by
  obtain ⟨hv, hc, _, hmaxc, hmins⟩ := conj1Witness6_params
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [conj1Cond1_def, conj1Cond2_def, conj1Cond3_def, hv, hc, hmaxc, hmins]

/-- **Table 1, Row 7 witness**: disjoint union of one directed 5-cycle
`(0, 1, 2, 3, 4)` and three directed 3-cycles `(5, 6, 7)`, `(8, 9, 10)`, `(11, 12, 13)`
(`v = 14`, `c = 4`, `s = 4`, `\overline{c} = 5`, `\underline{s} = 3`). -/
def conj1Witness7 : Digraph (Fin 14) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
    (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 5) ∨
    (u = 8 ∧ v = 9) ∨ (u = 9 ∧ v = 10) ∨ (u = 10 ∧ v = 8) ∨
    (u = 11 ∧ v = 12) ∨ (u = 12 ∧ v = 13) ∨ (u = 13 ∧ v = 11)

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj1Witness7.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def compIdxW7 : Fin 14 → Fin 4
  | 0 | 1 | 2 | 3 | 4 => 0
  | 5 | 6 | 7 => 1
  | 8 | 9 | 10 => 2
  | 11 | 12 | 13 => 3

private def nextW7 : Fin 14 → Fin 14
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  | 5 => 6 | 6 => 7 | 7 => 5
  | 8 => 9 | 9 => 10 | 10 => 8
  | 11 => 12 | 12 => 13 | 13 => 11

theorem conj1Witness7_hasIncidentArc : HasIncidentArc conj1Witness7 := by decide

theorem conj1Witness7_params :
    vertexCount (Fin 14) = 14 ∧ wccCount conj1Witness7 = 4 ∧ sccCount conj1Witness7 = 4 ∧
      maxWCCSize conj1Witness7 = 5 ∧ minSCCSize conj1Witness7 = 3 := by
  have hw := wcc_params_of_next (by decide : 0 < 4) conj1Witness7
    compIdxW7 nextW7 (by decide) (by decide) (by decide) (by decide)
  have hs := scc_params_of_next (by decide : 0 < 4) conj1Witness7
    compIdxW7 nextW7 (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hw.1, hs.1, hw.2.2, hs.2.1⟩

theorem conj1Witness7_case :
    (¬ conj1Cond1 conj1Witness7 ∧ ¬ conj1Cond2 conj1Witness7 ∧ ¬ conj1Cond3 conj1Witness7) ∧
      wccCount conj1Witness7 = vertexCount (Fin 14) / maxWCCSize conj1Witness7 + 2 := by
  obtain ⟨hv, hc, _, hmaxc, hmins⟩ := conj1Witness7_params
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp [conj1Cond1_def, conj1Cond2_def, conj1Cond3_def, hv, hc, hmaxc, hmins]

end Table1Witnesses

section Table2Witnesses

/-- **Table 2, Row 1 witness**: single vertex `0` with self-loop `0 → 0`
(`v = 1`, `s = 1`, `\underline{s} = 1`, `\overline{s} = 1`). -/
abbrev conj3Witness1 : Digraph (Fin 1) := conj1Witness1

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj3Witness1.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 0))

theorem conj3Witness1_hasIncidentArc : HasIncidentArc conj3Witness1 := conj1Witness1_hasIncidentArc

theorem conj3Witness1_params :
    vertexCount (Fin 1) = 1 ∧ sccCount conj3Witness1 = 1 ∧
      minSCCSize conj3Witness1 = 1 ∧ maxSCCSize conj3Witness1 = 1 := by
  have hs := scc_params_of_next (by decide : 0 < 1) conj3Witness1
    (fun _ ↦ 0) (fun u ↦ u) (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hs.1, hs.2.1, hs.2.2⟩

theorem conj3Witness1_case :
    (conj3Cond1 conj3Witness1 ∧ conj3Cond2 conj3Witness1) ∧
      maxSCCSize conj3Witness1 = vertexCount (Fin 1) := by
  obtain ⟨hv, hs, hmins, hmaxs⟩ := conj3Witness1_params
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    simp [conj3Cond1_def, conj3Cond2_def, hv, hs, hmins, hmaxs]

/-- **Table 2, Row 2 witness**: two vertices `0, 1` with directed arc
`0 → 1` (`v = 2`, `s = 2`, `\underline{s} = 1`, `\overline{s} = 1`). -/
abbrev conj3Witness2 : Digraph (Fin 2) := conj1Witness2

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj3Witness2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 1))

theorem conj3Witness2_hasIncidentArc : HasIncidentArc conj3Witness2 := conj1Witness2_hasIncidentArc

theorem conj3Witness2_params :
    vertexCount (Fin 2) = 2 ∧ sccCount conj3Witness2 = 2 ∧
      minSCCSize conj3Witness2 = 1 ∧ maxSCCSize conj3Witness2 = 1 := by
  have hs := scc_params_of_next (by decide : 0 < 2) conj3Witness2
    (fun u ↦ u) (fun u ↦ u) (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hs.1, hs.2.1, hs.2.2⟩

theorem conj3Witness2_case :
    (¬ conj3Cond1 conj3Witness2 ∧ ¬ conj3Cond2 conj3Witness2) ∧
      maxSCCSize conj3Witness2 =
        Nat.ceil (((vertexCount (Fin 2) - minSCCSize conj3Witness2 : ℕ) : ℚ) /
          ((sccCount conj3Witness2 - 1 : ℕ) : ℚ)) := by
  obtain ⟨hv, hs, hmins, hmaxs⟩ := conj3Witness2_params
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    simp [conj3Cond1_def, conj3Cond2_def, hv, hs, hmins, hmaxs]

end Table2Witnesses

section Table3Witnesses

/-- **Table 3, Row 1 witness**: single vertex `0` with self-loop `0 → 0`
(`v = 1`, `c = 1`, `\underline{c} = 1`, `\overline{s} = 1`, `\overline{c} = 1`). -/
abbrev conj4Witness1 : Digraph (Fin 1) := conj1Witness1

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj4Witness1.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u = 0 ∧ v = 0))

theorem conj4Witness1_hasIncidentArc : HasIncidentArc conj4Witness1 := conj1Witness1_hasIncidentArc

theorem conj4Witness1_params :
    vertexCount (Fin 1) = 1 ∧ wccCount conj4Witness1 = 1 ∧ minWCCSize conj4Witness1 = 1 ∧
      maxSCCSize conj4Witness1 = 1 ∧ maxWCCSize conj4Witness1 = 1 := by
  have hw := wcc_params_of_next (by decide : 0 < 1) conj4Witness1
    (fun _ ↦ 0) (fun u ↦ u) (by decide) (by decide) (by decide) (by decide)
  have hs := scc_params_of_next (by decide : 0 < 1) conj4Witness1
    (fun _ ↦ 0) (fun u ↦ u) (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hw.1, hw.2.1, hs.2.2, hw.2.2⟩

theorem conj4Witness1_case :
    conj4Cond1 conj4Witness1 ∧ maxWCCSize conj4Witness1 = minWCCSize conj4Witness1 := by
  obtain ⟨hv, hc, hminc, _, hmaxc⟩ := conj4Witness1_params
  refine ⟨?_, ?_⟩ <;>
    simp [conj4Cond1_def, hv, hc, hminc, hmaxc]

/-- **Table 3, Row 2 witness**: disjoint union of a directed 3-cycle
`(0, 1, 2)` and two self-looped isolated vertices `3 → 3` and `4 → 4`
(`v = 5`, `c = 3`, `\underline{c} = 1`, `\overline{s} = 3`, `\overline{c} = 3`). -/
def conj4Witness2 : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
    (u = 3 ∧ v = 3) ∨ (u = 4 ∧ v = 4)

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj4Witness2.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def compIdx4W2 : Fin 5 → Fin 3
  | 0 | 1 | 2 => 0
  | 3 => 1
  | 4 => 2

private def next4W2 : Fin 5 → Fin 5
  | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4

theorem conj4Witness2_hasIncidentArc : HasIncidentArc conj4Witness2 := by decide

theorem conj4Witness2_params :
    vertexCount (Fin 5) = 5 ∧ wccCount conj4Witness2 = 3 ∧ minWCCSize conj4Witness2 = 1 ∧
      maxSCCSize conj4Witness2 = 3 ∧ maxWCCSize conj4Witness2 = 3 := by
  have hw := wcc_params_of_next (by decide : 0 < 3) conj4Witness2
    compIdx4W2 next4W2 (by decide) (by decide) (by decide) (by decide)
  have hs := scc_params_of_next (by decide : 0 < 3) conj4Witness2
    compIdx4W2 next4W2 (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hw.1, hw.2.1, hs.2.2, hw.2.2⟩

theorem conj4Witness2_case :
    (¬ conj4Cond1 conj4Witness2 ∧ conj4Cond2 conj4Witness2) ∧
      maxWCCSize conj4Witness2 = maxSCCSize conj4Witness2 := by
  obtain ⟨hv, hc, hminc, hmaxs, hmaxc⟩ := conj4Witness2_params
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [conj4Cond1_def, hv, hc, hminc]
  · simp only [conj4Cond2_def, hv, hc, hminc, hmaxs]
    norm_num
  · simp [hmaxc, hmaxs]

/-- **Table 3, Row 3 witness**: directed arc `0 → 1` plus isolated vertex `2`
with self-loop `2 → 2`
(`v = 3`, `c = 2`, `\underline{c} = 1`, `\overline{s} = 1`, `\overline{c} = 2`). -/
abbrev conj4Witness3 : Digraph (Fin 3) := conj1Witness4

/-- Decidability of witness adjacency. -/
local instance : DecidableRel conj4Witness3.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

theorem conj4Witness3_hasIncidentArc : HasIncidentArc conj4Witness3 := conj1Witness4_hasIncidentArc

theorem conj4Witness3_params :
    vertexCount (Fin 3) = 3 ∧ wccCount conj4Witness3 = 2 ∧ minWCCSize conj4Witness3 = 1 ∧
      maxSCCSize conj4Witness3 = 1 ∧ maxWCCSize conj4Witness3 = 2 := by
  have hw := wcc_params_of_next (by decide : 0 < 2) conj4Witness3
    compIdxW4 nextW4 (by decide) (by decide) (by decide) (by decide)
  have hs := scc_params_of_next (by decide : 0 < 3) conj4Witness3
    (fun u ↦ u) (fun u ↦ u) (by decide) (by decide) (by decide) (by decide)
  exact ⟨rfl, hw.1, hw.2.1, hs.2.2, hw.2.2⟩

theorem conj4Witness3_case :
    (¬ conj4Cond1 conj4Witness3 ∧ ¬ conj4Cond2 conj4Witness3) ∧
      maxWCCSize conj4Witness3 =
        Nat.ceil (((vertexCount (Fin 3) - minWCCSize conj4Witness3 : ℕ) : ℚ) /
          ((wccCount conj4Witness3 - 1 : ℕ) : ℚ)) := by
  obtain ⟨hv, hc, hminc, hmaxs, hmaxc⟩ := conj4Witness3_params
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [conj4Cond1_def, hv, hc, hminc]
  · simp only [conj4Cond2_def, hv, hc, hminc, hmaxs]
    norm_num
  · simp [hv, hc, hminc, hmaxc]

end Table3Witnesses

end Papers.arxiv_2312_08990
