module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung T. K. Ha, Canh V. Pham, Tan D. Tran,
   Huan X. Hoang, "Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization
   under a Knapsack Constraint", arXiv:2309.12025 (v1), https://arxiv.org/abs/2309.12025.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12025.Defs

/-!
# Pair-Sequence Constructions and Hybrid Override Operations on $k$-Sets

This module extends `Papers.arxiv_2309_12025.Defs` with sequential pair construction `kOfPairs`
and the hybrid override operation $(\mathbf{o} \sqcup \mathbf{x}) \sqcup \mathbf{x}$ on canonical
`Optimization.KSubpartition`, used in the algorithm analyses of Section IV (lines 338–352,
428–436, 570–606, 684–691) of Dung T. K. Ha, Canh V. Pham, Tan D. Tran, and Huan X. Hoang,
*Robust Approximation Algorithms for Non-monotone $k$-Submodular Maximization under a Knapsack
Constraint* (`arXiv:2309.12025v1`).
-/

public section

namespace Papers.arxiv_2309_12025

open Finset Function Optimization

section KSetOverride

variable {k : ℕ} {V : Type*}

/-! ### Building a $k$-set from a list of element-coordinate pairs -/

/-- Construct a $k$-set by sequentially inserting pairs `(e, i)` from a list `ps`. -/
def kOfPairs [DecidableEq V] (ps : List (V × Fin k)) : KSet k V :=
  ps.foldl (fun acc p ↦ acc.assign p.2 p.1) ⊥

@[simp, grind =]
theorem kOfPairs_nil [DecidableEq V] : (kOfPairs [] : KSet k V) = ⊥ := by rfl

theorem kOfPairs_def [DecidableEq V] (ps : List (V × Fin k)) :
    kOfPairs ps = ps.foldl (fun acc p ↦ acc.assign p.2 p.1) ⊥ := by rfl

/-- Appending a single pair `(e, i)` to `ps` inserts `(e, i)` into `kOfPairs ps`. -/
theorem kOfPairs_append_singleton [DecidableEq V] (ps : List (V × Fin k)) (e : V) (i : Fin k) :
    kOfPairs (ps ++ [(e, i)]) = (kOfPairs ps).assign i e := by
  simp [kOfPairs_def, List.foldl_append]

@[simp, grind =]
theorem supp_kOfPairs [DecidableEq V] (ps : List (V × Fin k)) :
    (kOfPairs ps).supp = (ps.map Prod.fst).toFinset := by
  induction ps using List.reverseRecOn with
  | nil => simp
  | append_singleton ps p ih =>
    rw [kOfPairs_append_singleton, KSubpartition.supp_assign, ih]
    simp

/-- Appending a fresh element `(e, i)` whose first coordinate does not appear in `ps` acts by
disjoint join with the singleton `(e, i)`. -/
theorem kOfPairs_append_singleton_of_notMem [DecidableEq V] {ps : List (V × Fin k)}
    {e : V} (he : e ∉ ps.map Prod.fst) (i : Fin k) :
    kOfPairs (ps ++ [(e, i)]) = (kOfPairs ps).sqcup (kSingleton e i) := by
  rw [kOfPairs_append_singleton]
  apply assign_eq_sqcup_kSingleton_of_notMem_supp
  simpa using he

/-- Membership in component `i` of `kOfPairs ps` when first coordinates in `ps` are distinct. -/
theorem mem_kOfPairs_parts_iff [DecidableEq V] {ps : List (V × Fin k)}
    (hnodup : (ps.map Prod.fst).Nodup) {e : V} {i : Fin k} :
    e ∈ (kOfPairs ps).parts i ↔ (e, i) ∈ ps := by
  induction ps using List.reverseRecOn with
  | nil => simp
  | append_singleton ps p ih =>
    rcases p with ⟨a, j⟩
    rw [List.map_append, List.map_singleton, List.nodup_append] at hnodup
    have ha_notMem : a ∉ ps.map Prod.fst := by
      intro ha
      exact hnodup.2.2 a ha a (List.mem_singleton_self a) rfl
    rw [kOfPairs_append_singleton_of_notMem ha_notMem,
      sqcup_kSingleton_parts_of_notMem_supp (by simpa using ha_notMem)]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Finset.mem_insert, ih hnodup.1, List.mem_append, List.mem_singleton,
        Prod.mk.injEq, and_true]
      exact ⟨fun h ↦ h.elim (fun h' ↦ Or.inr h') Or.inl, fun h ↦ h.elim Or.inr Or.inl⟩
    · simp only [hij, ↓reduceIte, ih hnodup.1, List.mem_append, List.mem_singleton, Prod.mk.injEq]
      exact ⟨Or.inl, fun h ↦ h.elim id fun h' ↦ False.elim h'.2⟩

/-- Prefixes of a list of pairs with distinct first coordinates are monotone under `≤`. -/
theorem kOfPairs_take_mono [DecidableEq V] {ps : List (V × Fin k)}
    (hnodup : (ps.map Prod.fst).Nodup) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    kOfPairs (ps.take m₁) ≤ kOfPairs (ps.take m₂) := by
  intro i e he
  have h1 : ((ps.take m₁).map Prod.fst).Nodup :=
    hnodup.sublist ((List.take_sublist m₁ ps).map Prod.fst)
  have h2 : ((ps.take m₂).map Prod.fst).Nodup :=
    hnodup.sublist ((List.take_sublist m₂ ps).map Prod.fst)
  rw [mem_kOfPairs_parts_iff h1] at he
  rw [mem_kOfPairs_parts_iff h2]
  exact ((List.take_prefix_take_left (l := ps) hm).sublist).mem he

/-- Splitting a list of pairs with distinct first coordinates into `ps ++ qs` splits
`kOfPairs (ps ++ qs)` as a disjoint join. -/
theorem kOfPairs_append_of_nodup [DecidableEq V] {ps qs : List (V × Fin k)}
    (hnodup : ((ps ++ qs).map Prod.fst).Nodup) :
    kOfPairs (ps ++ qs) = (kOfPairs ps).sqcup (kOfPairs qs) := by
  have hnodup' := hnodup
  rw [List.map_append, List.nodup_append] at hnodup
  have hdisj : Disjoint (kOfPairs ps).supp (kOfPairs qs).supp := by
    rw [supp_kOfPairs, supp_kOfPairs, Finset.disjoint_left]
    intro e hep heq
    exact hnodup.2.2 e (by simpa using hep) e (by simpa using heq) rfl
  ext i e
  rw [sqcup_parts_of_disjoint_supp hdisj, Finset.mem_union,
    mem_kOfPairs_parts_iff hnodup',
    mem_kOfPairs_parts_iff hnodup.1, mem_kOfPairs_parts_iff hnodup.2.1, List.mem_append]

/-! ### The hybrid override operation $(\mathbf{o} \sqcup \mathbf{x}) \sqcup \mathbf{x}$ -/

/-- Elementwise characterization of $(\mathbf{o} \sqcup \mathbf{x}) \sqcup \mathbf{x}$:
$\mathbf{x}$ overrides $\mathbf{o}$ on $\mathrm{supp}(\mathbf{x})$ and preserves $\mathbf{o}$ on
$\mathrm{supp}(\mathbf{o}) \setminus \mathrm{supp}(\mathbf{x})$. -/
@[grind =]
theorem mem_sqcup_sqcup_self_parts [DecidableEq V] (o x : KSet k V) (i : Fin k) (e : V) :
    e ∈ ((o.sqcup x).sqcup x).parts i ↔ e ∈ x.parts i ∨ (e ∈ o.parts i ∧ e ∉ x.supp) := by
  constructor
  · intro h
    rw [KSubpartition.mem_sqcup_parts_iff] at h
    by_cases hxi : e ∈ x.parts i
    · exact Or.inl hxi
    · right
      have hoj : e ∈ (o.sqcup x).parts i := h.1.resolve_right hxi
      rw [KSubpartition.mem_sqcup_parts_iff] at hoj
      have hoi : e ∈ o.parts i := hoj.1.resolve_right hxi
      refine ⟨hoi, ?_⟩
      rw [KSubpartition.mem_supp_iff]
      rintro ⟨j, hxj⟩
      by_cases hji : j = i
      · subst hji; exact hxi hxj
      · exact (h.2 j hji).2 hxj
  · rintro (hxi | ⟨hoi, hnot⟩)
    · rw [KSubpartition.mem_sqcup_parts_iff]
      refine ⟨Or.inr hxi, fun j hji ↦ ⟨?_, x.notMem_parts_of_mem_of_ne hji.symm hxi⟩⟩
      rw [KSubpartition.mem_sqcup_parts_iff]
      intro hj
      exact (hj.2 i hji.symm).2 hxi
    · have hnot' : ∀ j, e ∉ x.parts j := fun j hj ↦ hnot (KSubpartition.mem_supp_iff.mpr ⟨j, hj⟩)
      have hoj : e ∈ (o.sqcup x).parts i := by
        rw [KSubpartition.mem_sqcup_parts_iff]
        exact ⟨Or.inl hoi, fun j hji ↦ ⟨o.notMem_parts_of_mem_of_ne hji.symm hoi, hnot' j⟩⟩
      rw [KSubpartition.mem_sqcup_parts_iff]
      refine ⟨Or.inl hoj, fun j hji ↦ ⟨?_, hnot' j⟩⟩
      exact (o.sqcup x).notMem_parts_of_mem_of_ne hji.symm hoj

/-- In $\mathbf{o}^j = (\mathbf{o} \sqcup \mathbf{x}) \sqcup \mathbf{x}$, one always has
$\mathbf{x} \sqsubseteq (\mathbf{o} \sqcup \mathbf{x}) \sqcup \mathbf{x}$. -/
theorem le_sqcup_sqcup_self [DecidableEq V] (o x : KSet k V) :
    x ≤ (o.sqcup x).sqcup x :=
  fun i _ he ↦ (mem_sqcup_sqcup_self_parts o x i _).mpr (Or.inl he)

/-- The support of $(\mathbf{o} \sqcup \mathbf{x}) \sqcup \mathbf{x}$ is
$\mathrm{supp}(\mathbf{o}) \cup \mathrm{supp}(\mathbf{x})$. -/
@[simp, grind =]
theorem supp_sqcup_sqcup_self [DecidableEq V] (o x : KSet k V) :
    ((o.sqcup x).sqcup x).supp = o.supp ∪ x.supp := by
  ext e
  simp only [KSubpartition.mem_supp_iff, mem_sqcup_sqcup_self_parts, Finset.mem_union]
  constructor
  · rintro ⟨i, hxi | ⟨hoi, _⟩⟩
    · exact Or.inr ⟨i, hxi⟩
    · exact Or.inl ⟨i, hoi⟩
  · intro h
    by_cases hx : ∃ i, e ∈ x.parts i
    · rcases hx with ⟨i, hxi⟩
      exact ⟨i, Or.inl hxi⟩
    · rcases h with ⟨i, hoi⟩ | h'
      · exact ⟨i, Or.inr ⟨hoi, hx⟩⟩
      · exact False.elim (hx h')

/-- When $e \notin \mathrm{supp}(\mathbf{x}) \cup \mathrm{supp}(\mathbf{o})$, overriding
$\mathbf{o}$ with $\mathbf{x} \sqcup (e, i)$ adjoins $(e, i)$ to
$(\mathbf{o} \sqcup \mathbf{x}) \sqcup \mathbf{x}$. -/
theorem sqcup_sqcup_kSingleton_of_notMem_supp [DecidableEq V] (o x : KSet k V) {e : V}
    (heo : e ∉ o.supp) (hex : e ∉ x.supp) (i : Fin k) :
    (o.sqcup (x.sqcup (kSingleton e i))).sqcup (x.sqcup (kSingleton e i)) =
      ((o.sqcup x).sqcup x).sqcup (kSingleton e i) := by
  have heox : e ∉ ((o.sqcup x).sqcup x).supp := by
    rw [supp_sqcup_sqcup_self]
    simp [heo, hex]
  ext j u
  rw [mem_sqcup_sqcup_self_parts, sqcup_kSingleton_parts_of_notMem_supp heox i j,
    sqcup_kSingleton_parts_of_notMem_supp hex i j,
    supp_sqcup_kSingleton_of_notMem_supp hex]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, Finset.mem_insert, mem_sqcup_sqcup_self_parts]
    constructor
    · rintro ((rfl | hux) | ⟨huo, hnot⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hux)
      · exact Or.inr (Or.inr ⟨huo, fun h ↦ hnot (Or.inr h)⟩)
    · rintro (rfl | hux | ⟨huo, hnot⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hux)
      · refine Or.inr ⟨huo, ?_⟩
        rintro (rfl | h')
        · exact heo (o.subset_supp j huo)
        · exact hnot h'
  · simp only [hji, ↓reduceIte, mem_sqcup_sqcup_self_parts, Finset.mem_insert, not_or]
    constructor
    · rintro (hux | ⟨huo, _, hnot⟩)
      · exact Or.inl hux
      · exact Or.inr ⟨huo, hnot⟩
    · rintro (hux | ⟨huo, hnot⟩)
      · exact Or.inl hux
      · exact Or.inr ⟨huo, fun h ↦ heo (h ▸ o.subset_supp j huo), hnot⟩

/-- When $e \in \mathbf{o}.\mathrm{parts}\ i$ and $e \notin \mathrm{supp}(\mathbf{x})$,
overriding $\mathbf{o}$ with $\mathbf{x} \sqcup (e, i)$ leaves $(\mathbf{o} \sqcup \mathbf{x})
\sqcup \mathbf{x}$ unchanged. -/
theorem sqcup_sqcup_kSingleton_of_mem_same [DecidableEq V] (o x : KSet k V) {e : V}
    {i : Fin k} (heo : e ∈ o.parts i) (hex : e ∉ x.supp) :
    (o.sqcup (x.sqcup (kSingleton e i))).sqcup (x.sqcup (kSingleton e i)) =
      (o.sqcup x).sqcup x := by
  ext j u
  simp only [mem_sqcup_sqcup_self_parts, sqcup_kSingleton_parts_of_notMem_supp hex i j,
    supp_sqcup_kSingleton_of_notMem_supp hex, Finset.mem_insert, not_or]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, Finset.mem_insert]
    constructor
    · rintro ((rfl | hux) | ⟨huo, _, hnot⟩)
      · exact Or.inr ⟨heo, hex⟩
      · exact Or.inl hux
      · exact Or.inr ⟨huo, hnot⟩
    · rintro (hux | ⟨huo, hnot⟩)
      · exact Or.inl (Or.inr hux)
      · by_cases hue : u = e
        · subst hue; exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨huo, hue, hnot⟩
  · simp only [hji, ↓reduceIte]
    constructor
    · rintro (hux | ⟨huo, _, hnot⟩)
      · exact Or.inl hux
      · exact Or.inr ⟨huo, hnot⟩
    · rintro (hux | ⟨huo, hnot⟩)
      · exact Or.inl hux
      · refine Or.inr ⟨huo, fun h ↦ ?_, hnot⟩
        subst h
        exact o.notMem_parts_of_mem_of_ne (Ne.symm hji) heo huo

/-- When $e \in \mathbf{o}.\mathrm{parts}\ m$ with $m \neq i$ and
$e \notin \mathrm{supp}(\mathbf{x})$, letting $\mathbf{x}' = \mathbf{x} \sqcup (e, i)$ and
$\mathbf{o}_{\mathrm{mid}} = (\mathbf{o} \sqcup \mathbf{x}') \sqcup \mathbf{x}$, we have
$e \notin \mathrm{supp}(\mathbf{o}_{\mathrm{mid}})$, $\mathbf{x} \sqsubseteq
\mathbf{o}_{\mathrm{mid}}$, $(\mathbf{o} \sqcup \mathbf{x}) \sqcup \mathbf{x} =
\mathbf{o}_{\mathrm{mid}} \sqcup (e, m)$, and $(\mathbf{o} \sqcup \mathbf{x}') \sqcup
\mathbf{x}' = \mathbf{o}_{\mathrm{mid}} \sqcup (e, i)$. -/
theorem sqcup_sqcup_prev_rel [DecidableEq V] (o x : KSet k V) {e : V}
    {m i : Fin k} (heo : e ∈ o.parts m) (hmi : m ≠ i) (hex : e ∉ x.supp) :
    e ∉ ((o.sqcup (x.sqcup (kSingleton e i))).sqcup x).supp ∧
      x ≤ (o.sqcup (x.sqcup (kSingleton e i))).sqcup x ∧
      (o.sqcup x).sqcup x =
        ((o.sqcup (x.sqcup (kSingleton e i))).sqcup x).sqcup (kSingleton e m) ∧
      (o.sqcup (x.sqcup (kSingleton e i))).sqcup (x.sqcup (kSingleton e i)) =
        ((o.sqcup (x.sqcup (kSingleton e i))).sqcup x).sqcup (kSingleton e i) := by
  let x' := x.sqcup (kSingleton e i)
  let o_mid := (o.sqcup x').sqcup x
  have he_mid : e ∉ o_mid.supp := by
    rw [KSubpartition.mem_supp_iff]
    rintro ⟨j, hj⟩
    rw [KSubpartition.mem_sqcup_parts_iff] at hj
    rcases hj.1 with hox | hx
    · rw [KSubpartition.mem_sqcup_parts_iff] at hox
      by_cases hji : j = i
      · subst hji
        exact (hox.2 m hmi).1 heo
      · refine (hox.2 i (Ne.symm hji)).2 ?_
        dsimp [x']
        rw [sqcup_kSingleton_parts_of_notMem_supp hex i i]
        simp
    · exact hex (x.subset_supp j hx)
  have hx_le : x ≤ o_mid := by
    intro j u hu
    have hne : u ≠ e := fun h ↦ hex (h ▸ x.subset_supp j hu)
    rw [KSubpartition.mem_sqcup_parts_iff]
    refine ⟨Or.inr hu, fun l hlj ↦ ⟨?_, x.notMem_parts_of_mem_of_ne hlj.symm hu⟩⟩
    rw [KSubpartition.mem_sqcup_parts_iff]
    intro h
    have hx'u : u ∈ x'.parts j := by
      dsimp [x']
      rw [sqcup_kSingleton_parts_of_notMem_supp hex i j]
      by_cases hji : j = i
      · subst hji; simp [hu]
      · simp [hji, hu]
    rcases h.1 with _ | hx'
    · exact (h.2 j hlj.symm).2 hx'u
    · dsimp [x'] at hx'
      rw [sqcup_kSingleton_parts_of_notMem_supp hex i l] at hx'
      by_cases hli : l = i
      · subst hli
        simp only [↓reduceIte, Finset.mem_insert, hne, false_or] at hx'
        exact x.notMem_parts_of_mem_of_ne hlj.symm hu hx'
      · simp only [hli, ↓reduceIte] at hx'
        exact x.notMem_parts_of_mem_of_ne hlj.symm hu hx'
  have hmid_mem : ∀ (j : Fin k) (u : V), u ≠ e →
      (u ∈ o_mid.parts j ↔ u ∈ x.parts j ∨ (u ∈ o.parts j ∧ u ∉ x.supp)) := by
    intro j u hne
    constructor
    · intro hu
      rw [KSubpartition.mem_sqcup_parts_iff] at hu
      by_cases hux : u ∈ x.parts j
      · exact Or.inl hux
      · right
        have hox : u ∈ (o.sqcup x').parts j := hu.1.resolve_right hux
        rw [KSubpartition.mem_sqcup_parts_iff] at hox
        have hx'not : u ∉ x'.parts j := by
          dsimp [x']
          rw [sqcup_kSingleton_parts_of_notMem_supp hex i j]
          by_cases hji : j = i
          · subst hji; simp [hne, hux]
          · simp [hji, hux]
        refine ⟨hox.1.resolve_right hx'not, ?_⟩
        rw [KSubpartition.mem_supp_iff]
        rintro ⟨l, hul⟩
        by_cases hlj : l = j
        · exact hux (hlj ▸ hul)
        · exact (hu.2 l hlj).2 hul
    · rintro (hux | ⟨huo, hnot⟩)
      · exact hx_le j hux
      · have hnot' : ∀ l, u ∉ x'.parts l := by
          intro l hl
          dsimp [x'] at hl
          rw [sqcup_kSingleton_parts_of_notMem_supp hex i l] at hl
          by_cases hli : l = i
          · subst hli
            simp only [↓reduceIte, Finset.mem_insert] at hl
            rcases hl with rfl | hlx
            · exact hne rfl
            · exact hnot (x.subset_supp l hlx)
          · simp only [hli, ↓reduceIte] at hl
            exact hnot (x.subset_supp l hl)
        have hnotx : ∀ l, u ∉ x.parts l := fun l hl ↦ hnot (x.subset_supp l hl)
        have hox : u ∈ (o.sqcup x').parts j := by
          rw [KSubpartition.mem_sqcup_parts_iff]
          exact ⟨Or.inl huo, fun l hlj ↦ ⟨o.notMem_parts_of_mem_of_ne hlj.symm huo, hnot' l⟩⟩
        rw [KSubpartition.mem_sqcup_parts_iff]
        exact ⟨Or.inl hox, fun l hlj ↦
          ⟨(o.sqcup x').notMem_parts_of_mem_of_ne hlj.symm hox, hnotx l⟩⟩
  refine ⟨he_mid, hx_le, ?_, ?_⟩
  · ext j u
    rw [mem_sqcup_sqcup_self_parts, sqcup_kSingleton_parts_of_notMem_supp he_mid m j]
    by_cases hue : u = e
    · subst hue
      by_cases hjm : j = m
      · subst hjm
        simp [heo, hex]
      · simp only [hjm, ↓reduceIte, o.notMem_parts_of_mem_of_ne (Ne.symm hjm) heo, false_and,
          or_false]
        exact ⟨fun h ↦ False.elim (hex (x.subset_supp j h)),
          fun h ↦ False.elim (he_mid (o_mid.subset_supp j h))⟩
    · by_cases hjm : j = m
      · subst hjm
        simp [hue, hmid_mem j u hue]
      · simp [hjm, hmid_mem j u hue]
  · ext j u
    rw [mem_sqcup_sqcup_self_parts, sqcup_kSingleton_parts_of_notMem_supp he_mid i j,
      sqcup_kSingleton_parts_of_notMem_supp hex i j,
      supp_sqcup_kSingleton_of_notMem_supp hex]
    by_cases hue : u = e
    · subst hue
      by_cases hji : j = i
      · subst hji; simp
      · simp only [hji, ↓reduceIte, Finset.mem_insert_self, not_true_eq_false, and_false, or_false]
        exact ⟨fun h ↦ False.elim (hex (x.subset_supp j h)),
          fun h ↦ False.elim (he_mid (o_mid.subset_supp j h))⟩
    · by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, Finset.mem_insert, hue, false_or, hmid_mem j u hue]
      · simp [hji, hue, hmid_mem j u hue]

end KSetOverride

end Papers.arxiv_2309_12025
