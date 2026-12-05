module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Philip B. Zhang,
   "Non-overlapping descents and ascents in stack-sortable permutations", arXiv:2310.17236,
   https://arxiv.org/abs/2310.17236. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2310_17236.Statistics

/-!
# Recursive Involution and Multi-Statistic Equidistribution on $SS_n$

This module formalizes Section 3 of Kitaev and Zhang (`arXiv:2310.17236v1`), constructing the
recursive involution $f$ on $SS_n = S_n(231)$ and proving the joint equidistribution of
non-overlapping descents/ascents together with classical descent, run, and record statistics
under standard Lean axioms:

- `wordLmax`, `wordLmax_toWord`: number of left-to-right maxima (`lmax`) on words, bridged on
  `ω.toWord` to `(permLeftToRightMaxima ω).card`.
- `wordInvolutionF`: recursive involution $f$ on $231$-avoiding permutation words over
  `List.range n`, sending $\pi = A n B$ to $f(\mathrm{red}(B))\, n\, (f(A))^+$.
- `involutionF`, `involutionF_involutive`, `involutionEquiv`: lifted involution and self-inverse
  equivalence on `{ω : Equiv.Perm (Fin n) // ω ∈ ssPerm n}`.
- `six_stat_equidistribution`, `eight_stat_equidistribution`: equidistribution of the $6$-tuples
  `(MND, MNA, asc, des, ldr, rar)` and `(MNA, MND, des, asc, rar, ldr)` and of the repaired
  $8$-tuples `(MND, MNA, asc, des, ldr, rar, lmax, rmax)` and
  `(MNA, MND, des, asc, rar, ldr, rmax, lmax)` over `ssPerm n`, stated directly on
  `Equiv.Perm.ascentCount`, `Equiv.Perm.descentCount`, and `permLeftToRightMaxima`.
- `mnd_mna_pair_equidistributed`, `mnd_mna_equidistributed`,
  `card_ssPerm_mna_eq_card_ssPerm_mnd`: equidistribution and fiber-cardinality equality of `MND`
  and `MNA` over `ssPerm n`.

## Source correspondence

- `main.tex` (`\label{sec-MND-MNA}`,
  `\label{8-stat-equidistribution-thm}`): recursive involution $f$ on $S_n(231)$, three-case
  inductive analysis across $(A \neq \varepsilon, B \neq \varepsilon)$,
  $(A = \varepsilon, B \neq \varepsilon)$, and $(A \neq \varepsilon, B = \varepsilon)$, and the
  resulting equidistribution of `MND` and `MNA`.
-/

public section

namespace Papers.arxiv_2310_17236

open Equiv Finset

section LeftToRightMaximaAndOrderMaps

private theorem two_step_rec_inv {α : Type*} {P : List α → Prop} (h0 : P []) (h1 : ∀ a, P [a])
    (h2 : ∀ a b xs, P xs → P (b :: xs) → P (a :: b :: xs)) : ∀ w : List α, P w := by
  have hpair : ∀ w : List α, P w ∧ (∀ y, P (y :: w)) := fun w ↦ by
    induction w with
    | nil => exact ⟨h0, h1⟩
    | cons b xs ih => exact ⟨ih.2 b, fun a ↦ h2 a b xs ih.1 (ih.2 b)⟩
  exact fun w ↦ (hpair w).1

/-- Number `lmax(w)` of left-to-right maxima of a word `w`, i.e., positions `i` such that
`w[j] < w[i]` for all `j < i`. -/
def wordLmax {α : Type*} [LinearOrder α] (w : List α) : ℕ :=
  ((Finset.univ : Finset (Fin w.length)).filter fun i ↦
    ∀ j : Fin w.length, j < i → w[j] < w[i]).card

/-- Definitional characterization of `wordLmax`. -/
theorem wordLmax_def {α : Type*} [LinearOrder α] (w : List α) :
    wordLmax w = ((Finset.univ : Finset (Fin w.length)).filter fun i ↦
      ∀ j : Fin w.length, j < i → w[j] < w[i]).card := by
  unfold wordLmax; rfl

@[simp] theorem wordLmax_nil {α : Type*} [LinearOrder α] : wordLmax ([] : List α) = 0 := by
  simp [wordLmax_def]

@[simp] theorem wordLmax_singleton {α : Type*} [LinearOrder α] (a : α) : wordLmax [a] = 1 := by
  rw [wordLmax_def]
  have hfilter : ((Finset.univ : Finset (Fin 1)).filter fun i : Fin 1 ↦
      ∀ j : Fin 1, j < i → ([a] : List α)[j] < ([a] : List α)[i]) = {0} := by
    ext i; fin_cases i; simp
  change ((Finset.univ : Finset (Fin 1)).filter fun i : Fin 1 ↦
    ∀ j : Fin 1, j < i → ([a] : List α)[j] < ([a] : List α)[i]).card = 1
  rw [hfilter]; rfl

/-- `wordLmax ω.toWord` coincides with the cardinality of `permLeftToRightMaxima ω`. -/
@[simp] theorem wordLmax_toWord {n : ℕ} (ω : Perm (Fin n)) :
    wordLmax ω.toWord = (permLeftToRightMaxima ω).card := by
  rw [wordLmax_def, permLeftToRightMaxima_def]
  have hlen := ω.length_toWord
  refine Finset.card_bij (fun i _ ↦ (⟨i.val, by have := i.isLt; omega⟩ : Fin n))
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨⟨i.val, by have := i.isLt; omega⟩, ?_, Fin.ext rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro j hj
    have hj' : (⟨j.val, by have := j.isLt; omega⟩ : Fin ω.toWord.length) < i := hj
    have hlt := hi ⟨j.val, by have := j.isLt; omega⟩ hj'
    simp only [Fin.getElem_fin, Equiv.Perm.getElem_toWord] at hlt
    exact Fin.lt_def.mpr (Fin.lt_def.mp hlt)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro j hj
    have hj' : (⟨j.val, by have := j.isLt; omega⟩ : Fin n) < i := hj
    have hlt := hi ⟨j.val, by have := j.isLt; omega⟩ hj'
    simp only [Fin.getElem_fin, Equiv.Perm.getElem_toWord]
    exact Fin.lt_def.mpr (Fin.lt_def.mp hlt)

private theorem wordStats_map_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {g : α → β} (hmono : ∀ x ∈ w, ∀ y ∈ w, g x < g y ↔ x < y) :
    wordAsc (w.map g) = wordAsc w ∧ wordDes (w.map g) = wordDes w ∧
      wordLdr (w.map g) = wordLdr w ∧ wordMnd (w.map g) = wordMnd w := by
  induction w using two_step_rec_inv with
  | h0 => simp
  | h1 _ => simp
  | h2 a b xs ih_xs ih_bxs =>
    have hab : g a < g b ↔ a < b := hmono a List.mem_cons_self b (by simp)
    have hba : g b < g a ↔ b < a := hmono b (by simp) a List.mem_cons_self
    rcases ih_xs (fun x hx y hy ↦ hmono x (by simp [hx]) y (by simp [hy])) with ⟨_, _, _, mnd_xs⟩
    rcases ih_bxs (fun x hx y hy ↦
      hmono x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) with
      ⟨asc_b, des_b, ldr_b, mnd_b⟩
    simp only [List.map_cons] at asc_b des_b ldr_b mnd_b ⊢
    refine ⟨by simp [hab, asc_b], by simp [hba, des_b], ?_, ?_⟩
    · rw [wordLdr_cons_cons, wordLdr_cons_cons]; simp only [hba]; split_ifs <;> simp [ldr_b]
    · rw [wordMnd_cons_cons, wordMnd_cons_cons]; simp only [hba]; split_ifs <;> simp [mnd_xs, mnd_b]

private theorem wordRar_map_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {g : α → β} (hmono : ∀ x ∈ w, ∀ y ∈ w, g x < g y ↔ x < y) :
    wordRar (w.map g) = wordRar w := by
  rw [wordRar_def, wordRar_def, ← List.map_reverse]
  exact (wordStats_map_of_lt_iff fun x hx y hy ↦
    hmono x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)).2.2.1

private theorem wordMna_map_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {g : α → β} (hmono : ∀ x ∈ w, ∀ y ∈ w, g x < g y ↔ x < y) :
    wordMna (w.map g) = wordMna w := by
  rw [← wordMnd_reverse, ← wordMnd_reverse w, ← List.map_reverse]
  exact (wordStats_map_of_lt_iff fun x hx y hy ↦
    hmono x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)).2.2.2

private theorem wordLmax_map_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {g : α → β} (hmono : ∀ x ∈ w, ∀ y ∈ w, g x < g y ↔ x < y) :
    wordLmax (w.map g) = wordLmax w := by
  rw [wordLmax_def, wordLmax_def]
  have hlen : (w.map g).length = w.length := List.length_map g
  refine Finset.card_bij (fun i _ ↦ (⟨i.val, hlen ▸ i.isLt⟩ : Fin w.length))
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ ⟨⟨i.val, hlen.symm ▸ i.isLt⟩, ?_, Fin.ext rfl⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro j hj
    have hj' : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin (w.map g).length) < i := hj
    have hlt := hi ⟨j.val, hlen.symm ▸ j.isLt⟩ hj'
    simp only [Fin.getElem_fin, List.getElem_map] at hlt ⊢
    exact (hmono _ (List.getElem_mem _) _ (List.getElem_mem _)).mp hlt
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro j hj
    have hj' : (⟨j.val, hlen ▸ j.isLt⟩ : Fin w.length) < i := hj
    have hlt := hi ⟨j.val, hlen ▸ j.isLt⟩ hj'
    simp only [Fin.getElem_fin, List.getElem_map] at hlt ⊢
    exact (hmono _ (List.getElem_mem _) _ (List.getElem_mem _)).mpr hlt

private theorem nodup_map_of_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {g : α → β} (hw : w.Nodup) (hmono : ∀ x ∈ w, ∀ y ∈ w, g x < g y ↔ x < y) :
    (w.map g).Nodup := by
  rw [List.nodup_iff_injective_getElem] at hw ⊢
  intro i j hij
  simp only [List.getElem_map] at hij
  have hi : i.val < w.length := by simpa using i.isLt
  have hj : j.val < w.length := by simpa using j.isLt
  have h1 : ¬ w[i.val] < w[j.val] := by
    rw [← hmono _ (List.getElem_mem hi) _ (List.getElem_mem hj), hij]; exact lt_irrefl _
  have h2 : ¬ w[j.val] < w[i.val] := by
    rw [← hmono _ (List.getElem_mem hj) _ (List.getElem_mem hi), hij]; exact lt_irrefl _
  have heq : (⟨i.val, hi⟩ : Fin w.length) = ⟨j.val, hj⟩ :=
    hw (le_antisymm (not_lt.mp h2) (not_lt.mp h1))
  exact Fin.ext (Fin.mk.inj heq)

private theorem pairwise_lt_stackSort_map_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    {w : List α} {g : α → β} (hw : w.Nodup) (hmono : ∀ x ∈ w, ∀ y ∈ w, g x < g y ↔ x < y) :
    (w.map g).stackSort.Pairwise (· < ·) ↔ w.stackSort.Pairwise (· < ·) := by
  rw [List.pairwise_lt_stackSort_iff (nodup_map_of_lt_iff hw hmono),
    List.pairwise_lt_stackSort_iff hw]
  simp only [List.length_map, List.getElem_map]
  refine ⟨fun h i j k hij hjk hk ↦ ?_, fun h i j k hij hjk hk ↦ ?_⟩ <;>
    have hi : i < w.length := hij.trans (hjk.trans hk) <;>
    have hj : j < w.length := hjk.trans hk
  · rw [← hmono _ (List.getElem_mem hk) _ (List.getElem_mem hi),
      ← hmono _ (List.getElem_mem hi) _ (List.getElem_mem hj)]
    exact h i j k hij hjk hk
  · rw [hmono _ (List.getElem_mem hk) _ (List.getElem_mem hi),
      hmono _ (List.getElem_mem hi) _ (List.getElem_mem hj)]
    exact h i j k hij hjk hk

end LeftToRightMaximaAndOrderMaps

section MaxSplitIdentities

variable {α : Type*} [LinearOrder α]

private theorem wordLdr_append_cons_max {U V : List α} {m : α}
    (hU : ∀ x ∈ U, x < m) (hV : ∀ y ∈ V, y < m) :
    wordLdr (U ++ m :: V) = if U = [] then 1 + wordLdr V else wordLdr U := by
  by_cases hUnil : U = []
  · subst hUnil; simp [wordLdr_cons_max hV]
  · simp only [hUnil, ↓reduceIte]
    refine wordLdr_append_of_le hUnil (List.cons_ne_nil m V) ?_
    rw [List.head_cons]; exact (hU _ (List.getLast_mem hUnil)).le

private theorem wordRar_append_cons_max {U V : List α} {m : α}
    (hU : ∀ x ∈ U, x < m) (hV : ∀ y ∈ V, y < m) :
    wordRar (U ++ m :: V) = if V = [] then 1 + wordRar U else wordRar V := by
  have hrev : (U ++ m :: V).reverse = V.reverse ++ m :: U.reverse := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [wordRar_def, hrev, wordLdr_append_cons_max
    (fun y hy ↦ hV y (List.mem_reverse.mp hy)) (fun x hx ↦ hU x (List.mem_reverse.mp hx))]
  simp [← wordRar_def]

private theorem wordAsc_append_cons_max {U V : List α} {m : α}
    (hU : ∀ x ∈ U, x < m) (hV : ∀ y ∈ V, y < m) :
    wordAsc (U ++ m :: V) = wordAsc U + (if U = [] then 0 else 1) + wordAsc V := by
  have hmV : wordAsc (m :: V) = wordAsc V := by
    cases V with
    | nil => simp
    | cons v vs => simp [wordAsc_cons_cons, not_lt.mpr (hV v List.mem_cons_self).le]
  by_cases hUnil : U = []
  · subst hUnil; simp [hmV]
  · rw [wordAsc_append_of_ne_nil hUnil (List.cons_ne_nil m V)]
    have hlt : U.getLast hUnil < (m :: V).head (List.cons_ne_nil m V) := by
      rw [List.head_cons]; exact hU _ (List.getLast_mem hUnil)
    simp only [hUnil, hlt, ↓reduceIte, hmV]

private theorem wordDes_append_cons_max {U V : List α} {m : α}
    (hU : ∀ x ∈ U, x < m) (hV : ∀ y ∈ V, y < m) :
    wordDes (U ++ m :: V) = wordDes U + (if V = [] then 0 else 1) + wordDes V := by
  have hmV : wordDes (m :: V) = (if V = [] then 0 else 1) + wordDes V := by
    cases V with
    | nil => simp
    | cons v vs => simp [wordDes_cons_cons, hV v List.mem_cons_self]
  by_cases hUnil : U = []
  · subst hUnil; simp [hmV]
  · rw [wordDes_append_of_ne_nil hUnil (List.cons_ne_nil m V)]
    have hle : U.getLast hUnil ≤ (m :: V).head (List.cons_ne_nil m V) := by
      rw [List.head_cons]; exact (hU _ (List.getLast_mem hUnil)).le
    simp only [not_lt.mpr hle, ↓reduceIte, hmV]; omega

private theorem wordMnd_append_cons_max {U V : List α} {m : α}
    (hU : ∀ x ∈ U, x < m) (hV : ∀ y ∈ V, y < m) :
    wordMnd (U ++ m :: V) = wordMnd U + wordMnd V + if Odd (wordLdr V) then 1 else 0 := by
  by_cases hUnil : U = []
  · subst hUnil; simp [wordMnd_cons_max hV]
  · have hle : U.getLast hUnil ≤ (m :: V).head (List.cons_ne_nil m V) := by
      rw [List.head_cons]; exact (hU _ (List.getLast_mem hUnil)).le
    rw [wordMnd_append_of_le hUnil (List.cons_ne_nil m V) hle, wordMnd_cons_max hV, Nat.add_assoc]

private theorem wordMna_append_cons_max {U V : List α} {m : α}
    (hU : ∀ x ∈ U, x < m) (hV : ∀ y ∈ V, y < m) :
    wordMna (U ++ m :: V) = wordMna U + wordMna V + if Odd (wordRar U) then 1 else 0 := by
  have hrev : (U ++ m :: V).reverse = V.reverse ++ m :: U.reverse := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [← wordMnd_reverse, hrev, wordMnd_append_cons_max
    (fun y hy ↦ hV y (List.mem_reverse.mp hy)) (fun x hx ↦ hU x (List.mem_reverse.mp hx)),
    wordMnd_reverse, wordMnd_reverse, ← wordRar_def]
  omega

private theorem wordLmax_append_cons_max {U V : List α} {m : α}
    (hU : ∀ x ∈ U, x < m) (hV : ∀ y ∈ V, y < m) :
    wordLmax (U ++ m :: V) = wordLmax U + 1 := by
  rw [wordLmax_def, wordLmax_def]
  let w := U ++ m :: V
  have hlen : w.length = U.length + 1 + V.length := by
    simp [w, List.length_append, List.length_cons]; omega
  have get_U : ∀ (k : ℕ) (hk : k < U.length), w[k]'(by omega) = U[k] :=
    fun k hk ↦ List.getElem_append_left hk
  have get_m : w[U.length]'(by omega) = m := by simp [w]
  have get_V : ∀ (k : ℕ) (hk : k < V.length), w[U.length + 1 + k]'(by omega) = V[k] := fun k hk ↦ by
    dsimp only [w]
    rw [List.getElem_append_right (show U.length ≤ U.length + 1 + k by omega)]
    simp [show U.length + 1 + k - U.length = k + 1 by omega]
  let idxM : Fin w.length := ⟨U.length, by omega⟩
  let embU : Fin U.length ↪ Fin w.length :=
    ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let S := (Finset.univ : Finset (Fin U.length)).filter fun i ↦
    ∀ j : Fin U.length, j < i → U[j] < U[i]
  have hnotMem : idxM ∉ S.map embU := by
    simp only [Finset.mem_map, not_exists, not_and]
    exact fun i _ h ↦ ne_of_lt i.isLt (congrArg Fin.val h)
  have hset : ((Finset.univ : Finset (Fin w.length)).filter fun i ↦
      ∀ j : Fin w.length, j < i → w[j] < w[i]) = insert idxM (S.map embU) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      Fin.getElem_fin]
    rcases lt_trichotomy i.val U.length with hiU | hiU | hiU
    · refine ⟨fun hi ↦ Or.inr ⟨⟨i.val, hiU⟩, ?_, Fin.ext rfl⟩, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin]
        intro j hj
        simpa [get_U j.val j.isLt, get_U i.val hiU] using hi ⟨j.val, by omega⟩ hj
      · rintro (hM | ⟨i', hi', rfl⟩)
        · exact absurd (congrArg Fin.val hM) (ne_of_lt hiU)
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin] at hi'
          intro j hj
          have hjU : j.val < U.length := lt_trans hj i'.isLt
          change w[j.val] < w[i'.val]
          rw [get_U j.val hjU, get_U i'.val i'.isLt]
          exact hi' ⟨j.val, hjU⟩ hj
    · refine ⟨fun _ ↦ Or.inl (Fin.ext hiU), fun _ j hj ↦ ?_⟩
      have hj_lt : j.val < i.val := hj
      have hjU : j.val < U.length := hiU ▸ hj_lt
      rw [get_U j.val hjU, show w[i.val] = m by simp [hiU, get_m]]
      exact hU _ (List.getElem_mem hjU)
    · refine ⟨fun hi ↦ ?_, ?_⟩
      · have hlt := hi idxM hiU
        obtain ⟨k, hk_eq⟩ : ∃ k, i.val = U.length + 1 + k := ⟨i.val - (U.length + 1), by omega⟩
        have hk : k < V.length := by omega
        have hwi : w[i.val] = V[k] := by simp [hk_eq, get_V k hk]
        rw [show w[idxM.val] = m from get_m, hwi] at hlt
        exact absurd hlt (not_lt.mpr (hV _ (List.getElem_mem hk)).le)
      · rintro (hM | ⟨i', _, h_eq⟩)
        · exact absurd (congrArg Fin.val hM) (ne_of_gt hiU)
        · have : i.val < U.length := by simpa [embU] using h_eq ▸ i'.isLt
          omega
  change ((Finset.univ : Finset (Fin w.length)).filter fun i ↦
    ∀ j : Fin w.length, j < i → w[j] < w[i]).card = S.card + 1
  rw [hset, Finset.card_insert_of_notMem hnotMem, Finset.card_map, Nat.add_comm]

private theorem wordRmax_append_cons_max {U V : List α} {m : α}
    (hU : ∀ x ∈ U, x < m) (hV : ∀ y ∈ V, y < m) (hUV : ∀ x ∈ U, ∀ y ∈ V, x < y) :
    wordRmax (U ++ m :: V) = 1 + wordRmax V := by
  have hrev : (U ++ m :: V).reverse.map OrderDual.toDual =
      ((m :: V).reverse.map OrderDual.toDual) ++ (U.reverse.map OrderDual.toDual) := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [wordRmax_def, hrev, wordLmin_append_gt (by simp)]
  · rw [← wordRmax_def (m :: V), wordRmax_cons_max hV]
  · intro a ha b hb
    rcases List.mem_map.mp ha with ⟨y, hy, rfl⟩
    rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩
    rw [OrderDual.toDual_lt_toDual]
    rcases (by simpa using List.mem_reverse.mp hy : y = m ∨ y ∈ V) with rfl | hyV
    · exact hU x (List.mem_reverse.mp hx)
    · exact hUV x (List.mem_reverse.mp hx) y hyV

private theorem wordRmax_map_of_lt_iff {β : Type*} [LinearOrder β]
    {w : List α} {g : α → β} (hw_nodup : w.Nodup) (hw_ss : w.stackSort.Pairwise (· < ·))
    (hmono : ∀ x ∈ w, ∀ y ∈ w, g x < g y ↔ x < y) :
    wordRmax (w.map g) = wordRmax w := by
  match h : w.splitMax with
  | (_, none, _) =>
    have hnil : w = [] := (List.splitMax_eq_none_iff w).mp (by rw [h])
    subst hnil; simp
  | (L, some m, R) =>
    have hcat : L ++ m :: R = w := List.splitMax_append_eq h
    have hLm : ∀ x ∈ L, x < m := fun _ hx ↦ List.splitMax_left_lt h hx
    have hRm : ∀ y ∈ R, y < m := fun _ hy ↦ List.splitMax_right_lt_of_nodup hw_nodup h hy
    have hss_eq : w.stackSort = L.stackSort ++ R.stackSort ++ [m] :=
      List.stackSort_eq_of_splitMax h
    rcases (List.pairwise_lt_append_stackSort_iff hw_nodup h).mp (hss_eq ▸ hw_ss) with
      ⟨_, hR_ss, hLR⟩
    have hR_nodup : R.Nodup := ((List.nodup_append.mp (hcat ▸ hw_nodup)).2.1).of_cons
    have hmemL : ∀ x ∈ L, x ∈ w := fun x hx ↦ hcat ▸ List.mem_append_left _ hx
    have hmemR : ∀ y ∈ R, y ∈ w := fun y hy ↦
      hcat ▸ List.mem_append_right _ (List.mem_cons_of_mem m hy)
    have hmem_m : m ∈ w := hcat ▸ List.mem_append_right _ List.mem_cons_self
    have hLgm : ∀ x' ∈ L.map g, x' < g m := fun x' hx' ↦ by
      rcases List.mem_map.mp hx' with ⟨x, hx, rfl⟩
      exact (hmono x (hmemL x hx) m hmem_m).mpr (hLm x hx)
    have hRgm : ∀ y' ∈ R.map g, y' < g m := fun y' hy' ↦ by
      rcases List.mem_map.mp hy' with ⟨y, hy, rfl⟩
      exact (hmono y (hmemR y hy) m hmem_m).mpr (hRm y hy)
    have hLRg : ∀ x' ∈ L.map g, ∀ y' ∈ R.map g, x' < y' := fun x' hx' y' hy' ↦ by
      rcases List.mem_map.mp hx' with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hy' with ⟨y, hy, rfl⟩
      exact (hmono x (hmemL x hx) y (hmemR y hy)).mpr (hLR x hx y hy)
    have ihR := wordRmax_map_of_lt_iff hR_nodup hR_ss
      (fun x hx y hy ↦ hmono x (hmemR x hx) y (hmemR y hy))
    rw [← hcat, List.map_append, List.map_cons, wordRmax_append_cons_max hLgm hRgm hLRg,
      wordRmax_append_cons_max hLm hRm hLR, ihR]
termination_by w.length
decreasing_by exact List.splitMax_right_length_lt h

end MaxSplitIdentities

section WordInvolution

private def IsRangeSSWord (n : ℕ) (w : List ℕ) : Prop :=
  w.Perm (List.range n) ∧ w.stackSort.Pairwise (· < ·)

private theorem perm_range_of_nodup_length_forall_lt {l : List ℕ} {n : ℕ}
    (hnodup : l.Nodup) (hlen : l.length = n) (hlt : ∀ x ∈ l, x < n) :
    l.Perm (List.range n) := by
  have hsub : l.toFinset ⊆ Finset.range n :=
    fun x hx ↦ Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hfeq : l.toFinset = Finset.range n := Finset.eq_of_subset_of_card_le hsub
    (by rw [List.toFinset_card_of_nodup hnodup, Finset.card_range, hlen])
  rw [List.perm_iff_count]
  intro a
  rw [List.Nodup.count hnodup, List.Nodup.count List.nodup_range]
  have hmem : a ∈ l ↔ a ∈ List.range n := by
    rw [← List.mem_toFinset, hfeq, Finset.mem_range, List.mem_range]
  simp [hmem]

private theorem splitMax_rangeSSWord {n : ℕ} {w A B : List ℕ} {m : ℕ}
    (hw : IsRangeSSWord n w) (hsplit : w.splitMax = (A, some m, B)) :
    n = A.length + 1 + B.length ∧ m = A.length + B.length ∧ IsRangeSSWord A.length A ∧
      (∀ y ∈ B, A.length ≤ y ∧ y < A.length + B.length) ∧
      IsRangeSSWord B.length (B.map (· - A.length)) := by
  rcases hw with ⟨hperm, hss⟩
  have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hcat : A ++ m :: B = w := List.splitMax_append_eq hsplit
  have hAm : ∀ x ∈ A, x < m := fun _ hx ↦ List.splitMax_left_lt hsplit hx
  have hBm : ∀ y ∈ B, y < m := fun _ hy ↦ List.splitMax_right_lt_of_nodup hnodup hsplit hy
  have hss_eq : w.stackSort = A.stackSort ++ B.stackSort ++ [m] :=
    List.stackSort_eq_of_splitMax hsplit
  rcases (List.pairwise_lt_append_stackSort_iff hnodup hsplit).mp (hss_eq ▸ hss) with
    ⟨hA_ss, hB_ss, hAB⟩
  have hn : n = A.length + 1 + B.length := by
    have h1 := hperm.length_eq
    rw [← hcat, List.length_append, List.length_cons, List.length_range] at h1; omega
  have hm_lt_n : m < n :=
    List.mem_range.mp (hperm.subset (hcat ▸ List.mem_append_right _ List.mem_cons_self))
  have hm_eq : m = A.length + B.length := by
    have htop : A.length + B.length ∈ w := hperm.symm.subset (List.mem_range.mpr (by omega))
    rw [← hcat, List.mem_append, List.mem_cons] at htop
    rcases htop with hA | hm' | hB
    · have := hAm _ hA; omega
    · exact hm'.symm
    · have := hBm _ hB; omega
  have hnodup_cat : (A ++ m :: B).Nodup := hcat ▸ hnodup
  have hA_nodup : A.Nodup := (List.nodup_append.mp hnodup_cat).1
  have hB_nodup : B.Nodup := ((List.nodup_append.mp hnodup_cat).2.1).of_cons
  have hA_lt : ∀ x ∈ A, x < A.length := by
    by_contra! hbad
    rcases hbad with ⟨x₀, hx₀A, hlen_le⟩
    have hfin : Finset.range A.length ⊆ A.toFinset := fun k hk ↦ by
      have hk_lt := Finset.mem_range.mp hk
      have hk_mem : k ∈ w := hperm.symm.subset (List.mem_range.mpr (by omega))
      rw [← hcat, List.mem_append, List.mem_cons] at hk_mem
      rcases hk_mem with hkA | hm' | hkB
      · exact List.mem_toFinset.mpr hkA
      · omega
      · have := hAB x₀ hx₀A k hkB; omega
    have hlt_card : (Finset.range A.length).card < A.toFinset.card :=
      Finset.card_lt_card ⟨hfin, fun h ↦
        not_lt_of_ge hlen_le (Finset.mem_range.mp (h (List.mem_toFinset.mpr hx₀A)))⟩
    rw [Finset.card_range, List.toFinset_card_of_nodup hA_nodup] at hlt_card
    exact lt_irrefl _ hlt_card
  have hA_perm : A.Perm (List.range A.length) :=
    perm_range_of_nodup_length_forall_lt hA_nodup rfl hA_lt
  have hB_bounds : ∀ y ∈ B, A.length ≤ y ∧ y < A.length + B.length := fun y hyB ↦
    ⟨by
      by_contra hlt
      have hyA : y ∈ A := hA_perm.symm.subset (List.mem_range.mpr (by omega))
      exact (List.nodup_append.mp hnodup_cat).2.2 y hyA y (List.mem_cons_of_mem m hyB) rfl,
      hm_eq ▸ hBm y hyB⟩
  have hmonoB : ∀ y₁ ∈ B, ∀ y₂ ∈ B, y₁ - A.length < y₂ - A.length ↔ y₁ < y₂ := fun y₁ h₁ y₂ h₂ ↦ by
    have := (hB_bounds y₁ h₁).1; have := (hB_bounds y₂ h₂).1; omega
  have hB₀_perm : (B.map (· - A.length)).Perm (List.range B.length) := by
    refine perm_range_of_nodup_length_forall_lt (nodup_map_of_lt_iff hB_nodup hmonoB)
      (List.length_map _) fun z hz ↦ ?_
    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
    have := hB_bounds y hy; omega
  exact ⟨hn, hm_eq, ⟨hA_perm, hA_ss⟩, hB_bounds,
    ⟨hB₀_perm, (pairwise_lt_stackSort_map_iff hB_nodup hmonoB).mpr hB_ss⟩⟩

/-- Recursive involution `f` on `231`-avoiding permutation words over `List.range n`, mapping
the empty word to `[]` and splitting a nonempty word at its maximum `(A, some m, B)` to form
`wordInvolutionF (B.map (· - A.length)) ++ [m] ++ (wordInvolutionF A).map (· + B.length)`. -/
def wordInvolutionF (w : List ℕ) : List ℕ :=
  match _h : w.splitMax with
  | (_, none, _) => []
  | (A, some m, B) =>
    wordInvolutionF (B.map (· - A.length)) ++ [m] ++ (wordInvolutionF A).map (· + B.length)
termination_by w.length
decreasing_by
  · simpa using List.splitMax_right_length_lt _h
  · exact List.splitMax_left_length_lt _h

@[simp] theorem wordInvolutionF_nil : wordInvolutionF [] = [] := by
  unfold wordInvolutionF; simp

/-- Unfolding equation for `wordInvolutionF` on a nonempty maximum split `(A, some m, B)`. -/
theorem wordInvolutionF_of_splitMax {w A B : List ℕ} {m : ℕ}
    (h : w.splitMax = (A, some m, B)) :
    wordInvolutionF w =
      wordInvolutionF (B.map (· - A.length)) ++ [m] ++
        (wordInvolutionF A).map (· + B.length) := by
  conv_lhs => unfold wordInvolutionF
  split <;> simp_all

private theorem eq_of_perm_range_of_orderIso {u v : List ℕ} {k : ℕ}
    (hu : u.Perm (List.range k)) (hv : v.Perm (List.range k))
    (hiso : ∀ (i j : ℕ) (hi : i < k) (hj : j < k),
      u[i]'(by rw [hu.length_eq, List.length_range]; exact hi) <
        u[j]'(by rw [hu.length_eq, List.length_range]; exact hj) ↔
      v[i]'(by rw [hv.length_eq, List.length_range]; exact hi) <
        v[j]'(by rw [hv.length_eq, List.length_range]; exact hj)) :
    u = v := by
  have hlen_u : u.length = k := by simpa using hu.length_eq
  have hlen_v : v.length = k := by simpa using hv.length_eq
  have hcount : ∀ {q : List ℕ} (hq : q.Perm (List.range k)) (hq_len : q.length = k)
      (i : Fin k), ((Finset.univ : Finset (Fin k)).filter fun j ↦
        q[j.val]'(hq_len ▸ j.isLt) < q[i.val]'(hq_len ▸ i.isLt)).card =
        q[i.val]'(hq_len ▸ i.isLt) := fun {q} hq hq_len i ↦ by
    have hq_nodup : q.Nodup := hq.nodup_iff.mpr List.nodup_range
    have hbij : ((Finset.univ : Finset (Fin k)).filter fun j ↦
        q[j.val]'(hq_len ▸ j.isLt) < q[i.val]'(hq_len ▸ i.isLt)).image
        (fun j ↦ q[j.val]'(hq_len ▸ j.isLt)) = Finset.range (q[i.val]'(hq_len ▸ i.isLt)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      refine ⟨by rintro ⟨_, hj, rfl⟩; exact hj, fun hx ↦ ?_⟩
      have hiq : i.val < q.length := hq_len ▸ i.isLt
      have hqi : q[i.val]'hiq < k := List.mem_range.mp (hq.subset (List.getElem_mem hiq))
      rcases List.mem_iff_getElem.mp (hq.symm.subset (List.mem_range.mpr (lt_trans hx hqi))) with
        ⟨j, hj, rfl⟩
      exact ⟨⟨j, hq_len ▸ hj⟩, hx, rfl⟩
    have hinj : Set.InjOn (fun j : Fin k ↦ q[j.val]'(hq_len ▸ j.isLt))
        ↑(Finset.univ.filter fun j : Fin k ↦
          q[j.val]'(hq_len ▸ j.isLt) < q[i.val]'(hq_len ▸ i.isLt)) := fun j₁ _ j₂ _ heq ↦ by
      have hfin : (⟨j₁.val, hq_len ▸ j₁.isLt⟩ : Fin q.length) = ⟨j₂.val, hq_len ▸ j₂.isLt⟩ :=
        List.nodup_iff_injective_getElem.mp hq_nodup heq
      exact Fin.ext (Fin.mk.inj hfin)
    rw [← Finset.card_image_of_injOn hinj, hbij, Finset.card_range]
  refine List.ext_getElem (hlen_u.trans hlen_v.symm) fun i hi₁ _ ↦ ?_
  have hik : i < k := hlen_u ▸ hi₁
  rw [← hcount hu hlen_u ⟨i, hik⟩, ← hcount hv hlen_v ⟨i, hik⟩]
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hiso j.val i j.isLt hik

private theorem map_val_redWord_eq_sub {l : List ℕ} {d : ℕ}
    (hge : ∀ x ∈ l, d ≤ x) (hperm : (l.map (· - d)).Perm (List.range l.length)) :
    (redWord l).map Fin.val = l.map (· - d) := by
  let u := (redWord l).map Fin.val
  let v := l.map (· - d)
  have hiso_red := isOrderIsomorphic_redWord l
  rw [isOrderIsomorphic_def] at hiso_red
  have hiso : ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length),
      u[i]'(by simp [u, hi]) < u[j]'(by simp [u, hj]) ↔
      v[i]'(by simp [v, hi]) < v[j]'(by simp [v, hj]) := fun i j hi hj ↦ by
    have h1 : (redWord l)[i]'(by simp [hi]) < (redWord l)[j]'(by simp [hj]) ↔ l[i] < l[j] :=
      hiso_red ⟨i, hi⟩ ⟨j, hj⟩
    have hdi : d ≤ l[i] := hge _ (List.getElem_mem hi)
    have hdj : d ≤ l[j] := hge _ (List.getElem_mem hj)
    simp only [u, v, List.getElem_map]
    rw [← Fin.lt_def, h1]
    omega
  have hv_nodup : v.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hu_nodup : u.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < l.length := by simpa [u] using i.isLt
    have hj : j.val < l.length := by simpa [u] using j.isLt
    have hij' : u[i.val]'(by simp [u, hi]) = u[j.val]'(by simp [u, hj]) := hij
    have hn1 : ¬ v[i.val]'(by simp [v, hi]) < v[j.val]'(by simp [v, hj]) := by
      rw [← hiso i.val j.val hi hj, hij']; exact lt_irrefl _
    have hn2 : ¬ v[j.val]'(by simp [v, hj]) < v[i.val]'(by simp [v, hi]) := by
      rw [← hiso j.val i.val hj hi, hij']; exact lt_irrefl _
    have hveq : v[i.val]'(by simp [v, hi]) = v[j.val]'(by simp [v, hj]) :=
      le_antisymm (not_lt.mp hn2) (not_lt.mp hn1)
    have hfin : (⟨i.val, by simp [v, hi]⟩ : Fin v.length) = ⟨j.val, by simp [v, hj]⟩ :=
      List.nodup_iff_injective_getElem.mp hv_nodup hveq
    exact Fin.ext (Fin.mk.inj hfin)
  have hu_perm : u.Perm (List.range l.length) := by
    refine perm_range_of_nodup_length_forall_lt hu_nodup (by simp [u]) fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
    exact y.isLt
  exact eq_of_perm_range_of_orderIso hu_perm hperm hiso

/-- On `231`-avoiding permutations of `List.range n`, `wordInvolutionF` preserves both
`Perm (List.range n)` and `231`-avoidance (`stackSort.Pairwise (· < ·)`). -/
theorem wordInvolutionF_perm_and_stackSort {n : ℕ} {w : List ℕ}
    (hperm : w.Perm (List.range n)) (hss : w.stackSort.Pairwise (· < ·)) :
    (wordInvolutionF w).Perm (List.range n) ∧
      (wordInvolutionF w).stackSort.Pairwise (· < ·) := by
  match h : w.splitMax with
  | (_, none, _) =>
    have hnil : w = [] := (List.splitMax_eq_none_iff w).mp (by rw [h])
    subst hnil
    have hn0 : n = 0 := by simpa using hperm.length_eq.symm
    subst hn0; simp
  | (A, some m, B) =>
    have hAlen : A.length < w.length := List.splitMax_left_length_lt h
    have hBlen : B.length < w.length := List.splitMax_right_length_lt h
    rcases splitMax_rangeSSWord ⟨hperm, hss⟩ h with
      ⟨hn_eq, hm_eq, ⟨hA_perm, hA_ss⟩, _, ⟨hB₀_perm, hB₀_ss⟩⟩
    rcases wordInvolutionF_perm_and_stackSort hA_perm hA_ss with ⟨hfA_perm, hfA_ss⟩
    rcases wordInvolutionF_perm_and_stackSort hB₀_perm hB₀_ss with ⟨hfB_perm, hfB_ss⟩
    let L' := wordInvolutionF (B.map (· - A.length))
    let R₀ := wordInvolutionF A
    let R' := R₀.map (· + B.length)
    have hL'_lt : ∀ x ∈ L', x < B.length := fun x hx ↦ List.mem_range.mp (hfB_perm.subset hx)
    have hR'_bounds : ∀ y ∈ R', B.length ≤ y ∧ y < A.length + B.length := fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      have := List.mem_range.mp (hfA_perm.subset hz); omega
    have hL'm : ∀ x ∈ L', x < m := fun x hx ↦ by have := hL'_lt x hx; omega
    have hR'm : ∀ y ∈ R', y < m := fun y hy ↦ by have := (hR'_bounds y hy).2; omega
    have hL'R' : ∀ x ∈ L', ∀ y ∈ R', x < y := fun x hx y hy ↦
      lt_of_lt_of_le (hL'_lt x hx) (hR'_bounds y hy).1
    have hR₀_nodup : R₀.Nodup := hfA_perm.nodup_iff.mpr List.nodup_range
    have hmonoR : ∀ x ∈ R₀, ∀ y ∈ R₀, x + B.length < y + B.length ↔ x < y :=
      fun _ _ _ _ ↦ by omega
    have hfw_nodup : (L' ++ m :: R').Nodup := by
      rw [List.nodup_append]
      refine ⟨hfB_perm.nodup_iff.mpr List.nodup_range,
        List.nodup_cons.mpr ⟨fun hmR ↦ lt_irrefl m (hR'm m hmR),
          nodup_map_of_lt_iff hR₀_nodup hmonoR⟩, fun x hx y hy hxy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyR
      · exact ne_of_lt (hL'm x hx) hxy
      · exact ne_of_lt (hL'R' x hx y hyR) hxy
    have hfw_len : (L' ++ m :: R').length = n := by
      have hlenL : L'.length = B.length := by simpa using hfB_perm.length_eq
      have hlenR : R'.length = A.length := by
        simp only [R', List.length_map]; simpa using hfA_perm.length_eq
      simp only [List.length_append, List.length_cons, hlenL, hlenR]; omega
    have hfw_perm : (L' ++ m :: R').Perm (List.range n) := by
      refine perm_range_of_nodup_length_forall_lt hfw_nodup hfw_len fun x hx ↦ ?_
      rcases List.mem_append.mp hx with hxL | hxMR
      · have := hL'm x hxL; omega
      · rcases List.mem_cons.mp hxMR with rfl | hxR
        · omega
        · have := hR'm x hxR; omega
    have hsplit' : (L' ++ m :: R').splitMax = (L', some m, R') :=
      List.splitMax_append_max_append L' R' m hL'm (fun y hy ↦ (hR'm y hy).le)
    have hss' : (L' ++ m :: R').stackSort.Pairwise (· < ·) := by
      rw [List.stackSort_eq_of_splitMax hsplit',
        List.pairwise_lt_append_stackSort_iff hfw_nodup hsplit']
      exact ⟨hfB_ss, (pairwise_lt_stackSort_map_iff hR₀_nodup hmonoR).mpr hfA_ss, hL'R'⟩
    have hfw : wordInvolutionF w = L' ++ m :: R' := by
      simp [wordInvolutionF_of_splitMax h, L', R', R₀, List.append_assoc]
    rw [hfw]; exact ⟨hfw_perm, hss'⟩
termination_by w.length
decreasing_by
  · exact hAlen
  · simpa using hBlen

/-- Compatibility of `wordInvolutionF` with `redWord`: on any `231`-avoiding permutation `w` of
`List.range n` with maximum split `(A, some m, B)`, `B.map (· - A.length)` coincides with
`(redWord B).map Fin.val` and `redWord` of `(wordInvolutionF A).map (· + B.length)` recovers
`wordInvolutionF A`. -/
theorem wordInvolutionF_eq_redWord {n : ℕ} {w A B : List ℕ} {m : ℕ}
    (hperm : w.Perm (List.range n)) (hss : w.stackSort.Pairwise (· < ·))
    (h : w.splitMax = (A, some m, B)) :
    wordInvolutionF w =
      wordInvolutionF ((redWord B).map Fin.val) ++ [m] ++
        (wordInvolutionF A).map (· + B.length) ∧
      (redWord ((wordInvolutionF A).map (· + B.length))).map Fin.val = wordInvolutionF A := by
  rcases splitMax_rangeSSWord ⟨hperm, hss⟩ h with
    ⟨_, _, ⟨hA_perm, hA_ss⟩, hB_bounds, ⟨hB₀_perm, _⟩⟩
  have hredB : (redWord B).map Fin.val = B.map (· - A.length) :=
    map_val_redWord_eq_sub (fun y hy ↦ (hB_bounds y hy).1) hB₀_perm
  rcases wordInvolutionF_perm_and_stackSort hA_perm hA_ss with ⟨hfA_perm, _⟩
  let shiftA := (wordInvolutionF A).map (· + B.length)
  have hsubA : shiftA.map (· - B.length) = wordInvolutionF A := by
    simp [shiftA, Function.comp_def]
  have hlenA : shiftA.length = A.length := by
    simp only [shiftA, List.length_map]; simpa using hfA_perm.length_eq
  refine ⟨by rw [wordInvolutionF_of_splitMax h, hredB], ?_⟩
  conv_rhs => rw [← hsubA]
  refine map_val_redWord_eq_sub (fun y hy ↦ ?_) ?_
  · rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; omega
  · rw [hsubA, hlenA]; exact hfA_perm

/-- On `231`-avoiding permutations of `List.range n`, `wordInvolutionF` is an involution:
`wordInvolutionF (wordInvolutionF w) = w`. -/
theorem wordInvolutionF_involutive {n : ℕ} {w : List ℕ}
    (hperm : w.Perm (List.range n)) (hss : w.stackSort.Pairwise (· < ·)) :
    wordInvolutionF (wordInvolutionF w) = w := by
  match h : w.splitMax with
  | (_, none, _) =>
    have hnil : w = [] := (List.splitMax_eq_none_iff w).mp (by rw [h])
    subst hnil; simp
  | (A, some m, B) =>
    have hAlen : A.length < w.length := List.splitMax_left_length_lt h
    have hBlen : B.length < w.length := List.splitMax_right_length_lt h
    have hcat : A ++ m :: B = w := List.splitMax_append_eq h
    rcases splitMax_rangeSSWord ⟨hperm, hss⟩ h with
      ⟨_, hm_eq, ⟨hA_perm, hA_ss⟩, hB_bounds, ⟨hB₀_perm, hB₀_ss⟩⟩
    have ihA := wordInvolutionF_involutive hA_perm hA_ss
    have ihB := wordInvolutionF_involutive hB₀_perm hB₀_ss
    rcases wordInvolutionF_perm_and_stackSort hA_perm hA_ss with ⟨hfA_perm, _⟩
    rcases wordInvolutionF_perm_and_stackSort hB₀_perm hB₀_ss with ⟨hfB_perm, _⟩
    let L' := wordInvolutionF (B.map (· - A.length))
    let R' := (wordInvolutionF A).map (· + B.length)
    have hL'm : ∀ x ∈ L', x < m := fun x hx ↦ by
      have := List.mem_range.mp (hfB_perm.subset hx); omega
    have hR'm : ∀ y ∈ R', y < m := fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      have := List.mem_range.mp (hfA_perm.subset hz); omega
    have hsplit' : (L' ++ m :: R').splitMax = (L', some m, R') :=
      List.splitMax_append_max_append L' R' m hL'm (fun y hy ↦ (hR'm y hy).le)
    have hlenL' : L'.length = B.length := by simpa using hfB_perm.length_eq
    have hlenR' : R'.length = A.length := by
      simp only [R', List.length_map]; simpa using hfA_perm.length_eq
    have hR'_sub : R'.map (· - L'.length) = wordInvolutionF A := by
      simp [R', hlenL', Function.comp_def]
    have hB_restore : (B.map (· - A.length)).map (· + A.length) = B := by
      rw [List.map_map]
      have h1 : B.map ((· + A.length) ∘ (· - A.length)) = B.map id :=
        List.map_congr_left fun y hy ↦ Nat.sub_add_cancel (hB_bounds y hy).1
      simpa using h1
    have hfw : wordInvolutionF w = L' ++ m :: R' := by
      simp [wordInvolutionF_of_splitMax h, L', R', List.append_assoc]
    rw [hfw, wordInvolutionF_of_splitMax hsplit', hR'_sub, ihA, hlenR']
    simp only [L', ihB, hB_restore, List.append_assoc, List.singleton_append, hcat]
termination_by w.length
decreasing_by
  · exact hAlen
  · simpa using hBlen

/-- Simultaneous $8$-statistic transformation law for `wordInvolutionF` on any `231`-avoiding
permutation `w` of `List.range n`. -/
theorem wordInvolutionF_stats {n : ℕ} {w : List ℕ}
    (hperm : w.Perm (List.range n)) (hss : w.stackSort.Pairwise (· < ·)) :
    wordMnd (wordInvolutionF w) = wordMna w ∧
      wordMna (wordInvolutionF w) = wordMnd w ∧
      wordAsc (wordInvolutionF w) = wordDes w ∧
      wordDes (wordInvolutionF w) = wordAsc w ∧
      wordLdr (wordInvolutionF w) = wordRar w ∧
      wordRar (wordInvolutionF w) = wordLdr w ∧
      wordLmax (wordInvolutionF w) = wordRmax w ∧
      wordRmax (wordInvolutionF w) = wordLmax w := by
  match h : w.splitMax with
  | (_, none, _) =>
    have hnil : w = [] := (List.splitMax_eq_none_iff w).mp (by rw [h])
    subst hnil; simp
  | (A, some m, B) =>
    have hAlen : A.length < w.length := List.splitMax_left_length_lt h
    have hBlen : B.length < w.length := List.splitMax_right_length_lt h
    have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range
    have hcat : A ++ m :: B = w := List.splitMax_append_eq h
    have hAm : ∀ x ∈ A, x < m := fun _ hx ↦ List.splitMax_left_lt h hx
    have hBm : ∀ y ∈ B, y < m := fun _ hy ↦ List.splitMax_right_lt_of_nodup hnodup h hy
    have hss_eq : w.stackSort = A.stackSort ++ B.stackSort ++ [m] :=
      List.stackSort_eq_of_splitMax h
    rcases (List.pairwise_lt_append_stackSort_iff hnodup h).mp (hss_eq ▸ hss) with ⟨_, hB_ss, hAB⟩
    have hB_nodup : B.Nodup := ((List.nodup_append.mp (hcat ▸ hnodup)).2.1).of_cons
    rcases splitMax_rangeSSWord ⟨hperm, hss⟩ h with
      ⟨_, hm_eq, ⟨hA_perm, hA_ss⟩, hB_bounds, ⟨hB₀_perm, hB₀_ss⟩⟩
    rcases wordInvolutionF_stats hA_perm hA_ss with
      ⟨ihA_mnd, ihA_mna, ihA_asc, ihA_des, ihA_ldr, ihA_rar, _, ihA_rmax⟩
    rcases wordInvolutionF_stats hB₀_perm hB₀_ss with
      ⟨ihB_mnd, ihB_mna, ihB_asc, ihB_des, ihB_ldr, ihB_rar, ihB_lmax, _⟩
    rcases wordInvolutionF_perm_and_stackSort hA_perm hA_ss with ⟨hfA_perm, hfA_ss⟩
    rcases wordInvolutionF_perm_and_stackSort hB₀_perm hB₀_ss with ⟨hfB_perm, _⟩
    let B₀ := B.map (· - A.length)
    let L' := wordInvolutionF B₀
    let R₀ := wordInvolutionF A
    let R' := R₀.map (· + B.length)
    have hmonoB : ∀ x ∈ B, ∀ y ∈ B, x - A.length < y - A.length ↔ x < y := fun x hx y hy ↦ by
      have := (hB_bounds x hx).1; have := (hB_bounds y hy).1; omega
    have hmonoR : ∀ x ∈ R₀, ∀ y ∈ R₀, x + B.length < y + B.length ↔ x < y :=
      fun _ _ _ _ ↦ by omega
    have hL'_lt : ∀ x ∈ L', x < B.length := fun x hx ↦ List.mem_range.mp (hfB_perm.subset hx)
    have hR'_bounds : ∀ y ∈ R', B.length ≤ y ∧ y < A.length + B.length := fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      have := List.mem_range.mp (hfA_perm.subset hz); omega
    have hL'm : ∀ x ∈ L', x < m := fun x hx ↦ by have := hL'_lt x hx; omega
    have hR'm : ∀ y ∈ R', y < m := fun y hy ↦ by have := (hR'_bounds y hy).2; omega
    have hL'R' : ∀ x ∈ L', ∀ y ∈ R', x < y := fun x hx y hy ↦
      lt_of_lt_of_le (hL'_lt x hx) (hR'_bounds y hy).1
    have hL'_nil : L' = [] ↔ B = [] := by
      rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff (l := B)]
      have hlen : L'.length = B.length := by simpa [L', B₀] using hfB_perm.length_eq
      rw [hlen]
    have hR'_nil : R' = [] ↔ A = [] := by
      rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff (l := A)]
      have hlen : R'.length = A.length := by
        simp only [R', R₀, List.length_map]; simpa using hfA_perm.length_eq
      rw [hlen]
    rcases wordStats_map_of_lt_iff hmonoB with ⟨hB_asc, hB_des, hB_ldr, hB_mnd⟩
    rcases wordStats_map_of_lt_iff hmonoR with ⟨hR_asc, hR_des, hR_ldr, hR_mnd⟩
    have hfw : wordInvolutionF w = L' ++ m :: R' := by
      simp [wordInvolutionF_of_splitMax h, L', B₀, R', R₀, List.append_assoc]
    rw [hfw, ← hcat]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [wordMnd_append_cons_max hL'm hR'm, wordMna_append_cons_max hAm hBm,
        hR_mnd, hR_ldr, ihB_mnd, ihA_mnd, ihA_ldr, wordMna_map_of_lt_iff hmonoB]; omega
    · rw [wordMna_append_cons_max hL'm hR'm, wordMnd_append_cons_max hAm hBm,
        wordMna_map_of_lt_iff hmonoR, ihB_mna, ihA_mna, ihB_rar, hB_mnd, hB_ldr]; omega
    · rw [wordAsc_append_cons_max hL'm hR'm, wordDes_append_cons_max hAm hBm,
        hR_asc, ihB_asc, ihA_asc, hB_des]
      by_cases hBn : B = []
      · simp [hBn, hL'_nil]
      · simp [hBn, hL'_nil]; omega
    · rw [wordDes_append_cons_max hL'm hR'm, wordAsc_append_cons_max hAm hBm,
        hR_des, ihB_des, ihA_des, hB_asc]
      by_cases hAn : A = []
      · simp [hAn, hR'_nil]
      · simp [hAn, hR'_nil]; omega
    · rw [wordLdr_append_cons_max hL'm hR'm, wordRar_append_cons_max hAm hBm,
        hR_ldr, ihB_ldr, ihA_ldr, wordRar_map_of_lt_iff hmonoB]
      by_cases hBn : B = [] <;> simp [hBn, hL'_nil]
    · rw [wordRar_append_cons_max hL'm hR'm, wordLdr_append_cons_max hAm hBm,
        wordRar_map_of_lt_iff hmonoR, ihB_rar, ihA_rar, hB_ldr]
      by_cases hAn : A = [] <;> simp [hAn, hR'_nil]
    · rw [wordLmax_append_cons_max hL'm hR'm, wordRmax_append_cons_max hAm hBm hAB,
        ihB_lmax, wordRmax_map_of_lt_iff hB_nodup hB_ss hmonoB, Nat.add_comm]
    · rw [wordRmax_append_cons_max hL'm hR'm hL'R', wordLmax_append_cons_max hAm hBm,
        wordRmax_map_of_lt_iff (hfA_perm.nodup_iff.mpr List.nodup_range) hfA_ss hmonoR,
        ihA_rmax, Nat.add_comm]
termination_by w.length
decreasing_by
  · exact hAlen
  · simpa using hBlen

end WordInvolution

section PermInvolutionAndEquidistribution

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ by simp

private theorem toWord_ssPerm_rangeSSWord {n : ℕ} {ω : Perm (Fin n)} (hω : ω ∈ ssPerm n) :
    IsRangeSSWord n (ω.toWord.map Fin.val) := by
  have hperm : (ω.toWord.map Fin.val).Perm (List.range n) := by
    rw [← map_val_finRange n]; exact ω.perm_toWord_finRange.map Fin.val
  have hmono : ∀ x ∈ ω.toWord, ∀ y ∈ ω.toWord, x.val < y.val ↔ x < y :=
    fun _ _ _ _ ↦ Fin.val_fin_lt
  have hss_fin : ω.toWord.stackSort.Pairwise (· < ·) := by
    rw [List.pairwise_lt_stackSort_iff ω.nodup_toWord]
    have hav := (Equiv.Perm.avoidsPattern_perm231_iff ω).mp (mem_ssPerm_iff.mp hω)
    intro i j k hij hjk hk
    have hk' : k < n := ω.length_toWord ▸ hk
    have hj' : j < n := hjk.trans hk'
    have hi' : i < n := hij.trans hj'
    simpa [Equiv.Perm.getElem_toWord] using hav ⟨i, hi'⟩ ⟨j, hj'⟩ ⟨k, hk'⟩ hij hjk
  exact ⟨hperm, (pairwise_lt_stackSort_map_iff ω.nodup_toWord hmono).mpr hss_fin⟩

private def permOfRangeSSWord {n : ℕ} (w : List ℕ) (hw : IsRangeSSWord n w) :
    {ω : Perm (Fin n) // ω ∈ ssPerm n} := by
  let wFin : List (Fin n) :=
    w.attach.map fun x ↦ ⟨x.1, List.mem_range.mp (hw.1.subset x.2)⟩
  have hwFin_map : wFin.map Fin.val = w := by simp [wFin, Function.comp_def]
  have hnodup : w.Nodup := hw.1.nodup_iff.mpr List.nodup_range
  have hwFin_nodup : wFin.Nodup := List.Nodup.of_map Fin.val (hwFin_map ▸ hnodup)
  have hlen : w.length = n := by simpa using hw.1.length_eq
  have hwFin_perm : wFin.Perm (List.finRange n) := by
    have hfeq : wFin.toFinset = Finset.univ := Finset.eq_of_subset_of_card_le
      (Finset.subset_univ _) (by
        rw [List.toFinset_card_of_nodup hwFin_nodup]
        simp [wFin, hlen])
    rw [List.perm_iff_count]
    intro a
    rw [List.Nodup.count hwFin_nodup, List.Nodup.count (List.nodup_finRange n)]
    have ha : a ∈ wFin := List.mem_toFinset.mp (hfeq ▸ Finset.mem_univ a)
    simp [ha, List.mem_finRange]
  refine ⟨Equiv.Perm.ofWord wFin hwFin_perm, ?_⟩
  rw [mem_ssPerm_iff, Equiv.Perm.avoidsPattern_perm231_iff]
  have hno231 := (List.pairwise_lt_stackSort_iff hnodup).mp hw.2
  intro i j k hij hjk
  have hget : ∀ r : Fin n, ((Equiv.Perm.ofWord wFin hwFin_perm) r).val =
      w[r.val]'(hlen ▸ r.isLt) := fun r ↦ by
    rw [Equiv.Perm.ofWord_apply]; simp [wFin]
  rw [← Fin.val_fin_lt, ← Fin.val_fin_lt (a := Equiv.Perm.ofWord wFin hwFin_perm i),
    hget k, hget i, hget j]
  exact hno231 i.val j.val k.val hij hjk (hlen ▸ k.isLt)

private theorem toWord_map_val_permOfRangeSSWord {n : ℕ} (w : List ℕ) (hw : IsRangeSSWord n w) :
    (permOfRangeSSWord w hw).1.toWord.map Fin.val = w := by
  simp [permOfRangeSSWord, Equiv.Perm.toWord_ofWord, Function.comp_def]

/-- Lifted involution `f` on stack-sortable permutations `{ω : Perm (Fin n) // ω ∈ ssPerm n}`. -/
def involutionF {n : ℕ} (ω : {ω : Perm (Fin n) // ω ∈ ssPerm n}) :
    {ω : Perm (Fin n) // ω ∈ ssPerm n} :=
  let hw := toWord_ssPerm_rangeSSWord ω.2
  permOfRangeSSWord (wordInvolutionF (ω.1.toWord.map Fin.val))
    (wordInvolutionF_perm_and_stackSort hw.1 hw.2)

/-- Word-level characterization of `involutionF`. -/
theorem toWord_map_val_involutionF {n : ℕ} (ω : {ω : Perm (Fin n) // ω ∈ ssPerm n}) :
    (involutionF ω).1.toWord.map Fin.val = wordInvolutionF (ω.1.toWord.map Fin.val) := by
  unfold involutionF
  exact toWord_map_val_permOfRangeSSWord _ _

/-- `involutionF` is an involution on `{ω : Perm (Fin n) // ω ∈ ssPerm n}`. -/
theorem involutionF_involutive {n : ℕ} : Function.Involutive (involutionF (n := n)) := by
  intro ω
  apply Subtype.ext
  apply Equiv.Perm.toWord_injective
  apply List.map_injective_iff.mpr Fin.val_injective
  have hw := toWord_ssPerm_rangeSSWord ω.2
  rw [toWord_map_val_involutionF, toWord_map_val_involutionF,
    wordInvolutionF_involutive hw.1 hw.2]

/-- Self-inverse bijection on `{ω : Perm (Fin n) // ω ∈ ssPerm n}` induced by `involutionF`. -/
def involutionEquiv (n : ℕ) :
    {ω : Perm (Fin n) // ω ∈ ssPerm n} ≃ {ω : Perm (Fin n) // ω ∈ ssPerm n} :=
  involutionF_involutive.toPerm

@[simp] theorem involutionEquiv_apply {n : ℕ} (ω : {ω : Perm (Fin n) // ω ∈ ssPerm n}) :
    involutionEquiv n ω = involutionF ω := by
  unfold involutionEquiv; simp

/-- Simultaneous $8$-statistic transformation law for `involutionF` on `ssPerm n`. -/
theorem involutionF_stats {n : ℕ} (ω : {ω : Perm (Fin n) // ω ∈ ssPerm n}) :
    permMnd (involutionF ω).1 = permMna ω.1 ∧
      permMna (involutionF ω).1 = permMnd ω.1 ∧
      (involutionF ω).1.ascentCount = ω.1.descentCount ∧
      (involutionF ω).1.descentCount = ω.1.ascentCount ∧
      permLdr (involutionF ω).1 = permRar ω.1 ∧
      permRar (involutionF ω).1 = permLdr ω.1 ∧
      (permLeftToRightMaxima (involutionF ω).1).card = permRmax ω.1 ∧
      permRmax (involutionF ω).1 = (permLeftToRightMaxima ω.1).card := by
  have hw := toWord_ssPerm_rangeSSWord ω.2
  have hmono : ∀ (p : Perm (Fin n)), ∀ x ∈ p.toWord, ∀ y ∈ p.toWord, x.val < y.val ↔ x < y :=
    fun _ _ _ _ _ ↦ Fin.val_fin_lt
  have hss_fin : ∀ {p : Perm (Fin n)}, p ∈ ssPerm n → p.toWord.stackSort.Pairwise (· < ·) :=
    fun {p} hp ↦ (pairwise_lt_stackSort_map_iff p.nodup_toWord (hmono p)).mp
      (toWord_ssPerm_rangeSSWord hp).2
  have hstats := wordInvolutionF_stats hw.1 hw.2
  rw [← toWord_map_val_involutionF] at hstats
  rcases wordStats_map_of_lt_iff (hmono (involutionF ω).1) with ⟨fa, fd, fl, fm⟩
  rcases wordStats_map_of_lt_iff (hmono ω.1) with ⟨wa, wd, wl, wm⟩
  simp only [permMnd_def, permMna_def, ← wordAsc_toWord, ← wordDes_toWord, permLdr_def,
    permRar_def, ← wordLmax_toWord, permRmax_def]
  simpa only [fa, fd, fl, fm, wa, wd, wl, wm,
    wordMna_map_of_lt_iff (hmono _), wordRar_map_of_lt_iff (hmono _),
    wordLmax_map_of_lt_iff (hmono _),
    wordRmax_map_of_lt_iff (involutionF ω).1.nodup_toWord (hss_fin (involutionF ω).2) (hmono _),
    wordRmax_map_of_lt_iff ω.1.nodup_toWord (hss_fin ω.2) (hmono _)] using hstats

/-- Equidistribution of the $8$-tuples `(MND, MNA, asc, des, ldr, rar, lmax, rmax)` and
`(MNA, MND, des, asc, rar, ldr, rmax, lmax)` over `ssPerm n` for every `n ≥ 0`. -/
theorem eight_stat_equidistribution (n : ℕ) :
    Equidistributed (ssPerm n)
      (fun ω ↦ ![permMnd ω, permMna ω, ω.ascentCount, ω.descentCount,
        permLdr ω, permRar ω, (permLeftToRightMaxima ω).card, permRmax ω])
      (fun ω ↦ ![permMna ω, permMnd ω, ω.descentCount, ω.ascentCount,
        permRar ω, permLdr ω, permRmax ω, (permLeftToRightMaxima ω).card]) := by
  refine Equidistributed.ofBijection _ _ _ (involutionEquiv n) fun ω ↦ ?_
  rcases involutionF_stats ω with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  ext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]

/-- Equidistribution of the $6$-tuples `(MND, MNA, asc, des, ldr, rar)` and
`(MNA, MND, des, asc, rar, ldr)` over `ssPerm n` for every `n ≥ 0`. -/
theorem six_stat_equidistribution (n : ℕ) :
    Equidistributed (ssPerm n)
      (fun ω ↦ ![permMnd ω, permMna ω, ω.ascentCount, ω.descentCount, permLdr ω, permRar ω])
      (fun ω ↦ ![permMna ω, permMnd ω, ω.descentCount, ω.ascentCount, permRar ω, permLdr ω]) := by
  refine Equidistributed.ofBijection _ _ _ (involutionEquiv n) fun ω ↦ ?_
  rcases involutionF_stats ω with ⟨h1, h2, h3, h4, h5, h6, _, _⟩
  ext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]

/-- Symmetric equidistribution of `(MND, MNA)` and `(MNA, MND)` over `ssPerm n`. -/
theorem mnd_mna_pair_equidistributed (n : ℕ) :
    Equidistributed (ssPerm n) (fun ω ↦ ![permMnd ω, permMna ω])
      (fun ω ↦ ![permMna ω, permMnd ω]) := by
  refine Equidistributed.ofBijection _ _ _ (involutionEquiv n) fun ω ↦ ?_
  rcases involutionF_stats ω with ⟨h1, h2, _, _, _, _, _, _⟩
  ext i; fin_cases i <;> simp [h1, h2]

/-- `MND` and `MNA` are equidistributed over `ssPerm n` for every `n ≥ 0`. -/
theorem mnd_mna_equidistributed (n : ℕ) :
    Equidistributed (ssPerm n) (fun ω ↦ ![permMnd ω]) (fun ω ↦ ![permMna ω]) := by
  refine Equidistributed.ofBijection _ _ _ (involutionEquiv n) fun ω ↦ ?_
  rcases involutionF_stats ω with ⟨_, h2, _, _, _, _, _, _⟩
  ext i; fin_cases i; simp [h2]

/-- For all `n, k : ℕ`, the number of `231`-avoiding permutations of `Fin n` with `MNA = k`
equals the number with `MND = k`. -/
theorem card_ssPerm_mna_eq_card_ssPerm_mnd (n k : ℕ) :
    ((ssPerm n).filter fun ω ↦ permMna ω = k).card =
      ((ssPerm n).filter fun ω ↦ permMnd ω = k).card := by
  have h := ((mnd_mna_equidistributed n).card_filter_eq ![k]).symm
  have h1 : (fun ω : Perm (Fin n) ↦ (![permMna ω] : Fin 1 → ℕ) = ![k]) =
      (fun ω ↦ permMna ω = k) := by
    ext ω; exact ⟨fun heq ↦ congrFun heq 0, fun hk ↦ by ext i; fin_cases i; exact hk⟩
  have h2 : (fun ω : Perm (Fin n) ↦ (![permMnd ω] : Fin 1 → ℕ) = ![k]) =
      (fun ω ↦ permMnd ω = k) := by
    ext ω; exact ⟨fun heq ↦ congrFun heq 0, fun hk ↦ by ext i; fin_cases i; exact hk⟩
  simpa only [h1, h2] using h

end PermInvolutionAndEquidistribution

section SourceErrataCounterexample

/-- The `231`-avoiding permutation `132` on `Fin 3`, given by swapping `1` and `2`. -/
def perm132Fin3 : Perm (Fin 3) := Equiv.swap 1 2

/-- `perm132Fin3` belongs to `ssPerm 3`. -/
theorem perm132Fin3_mem_ssPerm : perm132Fin3 ∈ ssPerm 3 := by
  rw [mem_ssPerm_iff]
  decide

private theorem toWord_perm132Fin3 : perm132Fin3.toWord = [0, 2, 1] := by
  rw [Equiv.Perm.toWord_def]
  decide

private theorem perm132Fin3_lmin_eq_one : (permLeftToRightMinima perm132Fin3).card = 1 := by
  rw [← wordLmin_toWord, toWord_perm132Fin3]
  refine wordLmin_cons_min fun x hx ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> decide

private theorem perm132Fin3_rmin_eq_two : permRmin perm132Fin3 = 2 := by
  rw [permRmin_def, toWord_perm132Fin3, wordRmin_def]
  have hrev : ([0, 2, 1] : List (Fin 3)).reverse = [1, 2] ++ [0] := rfl
  rw [hrev, wordLmin_append_min]
  · have h12 : wordLmin ([1, 2] : List (Fin 3)) = 1 := by
      refine wordLmin_cons_min fun x hx ↦ ?_
      simp only [List.mem_singleton] at hx
      subst hx; decide
    rw [h12]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide

/-- Genuine-carrier counterexample on `ssPerm 3`: the `231`-avoiding permutation `132` is fixed by
`involutionF`, yet has `(permLeftToRightMinima ω₀.1).card = 1` and `permRmin = 2`. -/
theorem perm132_involutionF_lmin_rmin_counterexample :
    let ω₀ : {ω : Perm (Fin 3) // ω ∈ ssPerm 3} := ⟨perm132Fin3, perm132Fin3_mem_ssPerm⟩
    involutionF ω₀ = ω₀ ∧ (permLeftToRightMinima ω₀.1).card = 1 ∧ permRmin ω₀.1 = 2 := by
  dsimp only
  refine ⟨?_, perm132Fin3_lmin_eq_one, perm132Fin3_rmin_eq_two⟩
  apply Subtype.ext
  apply Equiv.Perm.toWord_injective
  apply List.map_injective_iff.mpr Fin.val_injective
  rw [toWord_map_val_involutionF, toWord_perm132Fin3]
  have hmap : ([0, 2, 1] : List (Fin 3)).map Fin.val = [0, 2, 1] := rfl
  rw [hmap]
  have hsplit : ([0, 2, 1] : List ℕ).splitMax = ([0], some 2, [1]) :=
    List.splitMax_append_max_append [0] [1] 2 (by decide) (by decide)
  have hsplit0 : ([0] : List ℕ).splitMax = ([], some 0, []) := List.splitMax_singleton 0
  rw [wordInvolutionF_of_splitMax hsplit]
  simp [wordInvolutionF_of_splitMax hsplit0]

/-- Direct generating-polynomial disproof at `n = 3`: evaluating the $8$-variable monomial sum on
`ssPerm 3` at `t = ![1, 1, 1, 1, 1, 1, 2, 1]` yields `20` for `(lmin, rmin)` (`2^1 + 2^1 + 2^2 +
2^2 + 2^3`) versus `22` for `(rmin, lmin)` (`2^3 + 2^2 + 2^2 + 2^2 + 2^1`). -/
theorem not_eight_stat_lmin_rmin_sum_pow :
    let t : Fin 8 → ℕ := ![1, 1, 1, 1, 1, 1, 2, 1]
    let s : Perm (Fin 3) → Fin 8 → ℕ := fun ω ↦
      ![permMnd ω, permMna ω, ω.ascentCount, ω.descentCount,
        permLdr ω, permRar ω, (permLeftToRightMinima ω).card, permRmin ω]
    let s' : Perm (Fin 3) → Fin 8 → ℕ := fun ω ↦
      ![permMna ω, permMnd ω, ω.descentCount, ω.ascentCount,
        permRar ω, permLdr ω, permRmin ω, (permLeftToRightMinima ω).card]
    (∑ ω ∈ ssPerm 3, ∏ i : Fin 8, t i ^ s ω i = 20) ∧
      (∑ ω ∈ ssPerm 3, ∏ i : Fin 8, t i ^ s' ω i = 22) ∧
      ¬ (∀ u : Fin 8 → ℕ,
        ∑ ω ∈ ssPerm 3, ∏ i : Fin 8, u i ^ s ω i =
          ∑ ω ∈ ssPerm 3, ∏ i : Fin 8, u i ^ s' ω i) := by
  dsimp only
  have hlhs : (∑ ω ∈ ssPerm 3, ∏ i : Fin 8, (![1, 1, 1, 1, 1, 1, 2, 1] : Fin 8 → ℕ) i ^
      (![permMnd ω, permMna ω, ω.ascentCount, ω.descentCount,
        permLdr ω, permRar ω, (permLeftToRightMinima ω).card, permRmin ω] : Fin 8 → ℕ) i) =
      ∑ ω ∈ ssPerm 3, 2 ^ (permLeftToRightMinima ω).card := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp [Fin.prod_univ_eight]
  have hrhs : (∑ ω ∈ ssPerm 3, ∏ i : Fin 8, (![1, 1, 1, 1, 1, 1, 2, 1] : Fin 8 → ℕ) i ^
      (![permMna ω, permMnd ω, ω.descentCount, ω.ascentCount,
        permRar ω, permLdr ω, permRmin ω, (permLeftToRightMinima ω).card] : Fin 8 → ℕ) i) =
      ∑ ω ∈ ssPerm 3, 2 ^ permRmin ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp [Fin.prod_univ_eight, permRmin_eq_card_filter]
  have h20 : (∑ ω ∈ ssPerm 3, 2 ^ (permLeftToRightMinima ω).card) = 20 := by
    simp only [ssPerm_def, permLeftToRightMinima_def]
    decide
  have h22 : (∑ ω ∈ ssPerm 3, 2 ^ permRmin ω) = 22 := by
    simp only [ssPerm_def, permRmin_eq_card_filter]
    decide
  rw [hlhs, h20, hrhs, h22]
  refine ⟨rfl, rfl, fun hall ↦ ?_⟩
  have h := hall ![1, 1, 1, 1, 1, 1, 2, 1]
  rw [hlhs, h20, hrhs, h22] at h
  omega

/-- Genuine-carrier counterexample at `n = 3` showing that the `8`-tuple with
`((permLeftToRightMinima ω).card, permRmin ω)` and
`(permRmin ω, (permLeftToRightMinima ω).card)` is not equidistributed over `ssPerm 3`. -/
theorem not_eight_stat_lmin_rmin_equidistributed :
    ¬ Equidistributed (ssPerm 3)
      (fun ω ↦ ![permMnd ω, permMna ω, ω.ascentCount, ω.descentCount,
        permLdr ω, permRar ω, (permLeftToRightMinima ω).card, permRmin ω])
      (fun ω ↦ ![permMna ω, permMnd ω, ω.descentCount, ω.ascentCount,
        permRar ω, permLdr ω, permRmin ω, (permLeftToRightMinima ω).card]) := by
  intro heq
  exact not_eight_stat_lmin_rmin_sum_pow.2.2 fun u ↦ heq.sum_prod_pow_eq u

end SourceErrataCounterexample

end Papers.arxiv_2310_17236
end
