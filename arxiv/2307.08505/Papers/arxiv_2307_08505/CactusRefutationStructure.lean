module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08505.CactusRefutationGraph

/-!
# Cactus and Cut-Vertex Structure of `roseGraph` (`arXiv:2307.08505`)

Proves that the `b = 224` counterexample graph `roseGraph` is a cactus graph (`rose_isCactus`),
has `.hub` as a cut-vertex (`isCutVertex_hub_roseGraph`), and characterizes every cut-vertex of
`roseGraph` (`rose_cutVertex_mem_candidates`).
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph

section CounterexampleCactusStructure

/-! ### `roseGraph` is a cactus graph and cut-vertex characterization -/

/-- Helper: a vertex of a cycle `c` has two distinct neighbors in `c.support`. -/
private lemma exists_two_adj_in_cycle {u x : RoseVert} (c : roseGraph.Walk u u) (hc : c.IsCycle)
    (hx : x ∈ c.support) :
    ∃ y₁ y₂ : RoseVert, y₁ ≠ y₂ ∧ roseGraph.Adj x y₁ ∧ roseGraph.Adj x y₂ ∧
      y₁ ∈ c.support ∧ y₂ ∈ c.support ∧ s(x, y₁) ∈ c.edges ∧ s(x, y₂) ∈ c.edges := by
  let cr := c.rotate x hx
  have hcr : cr.IsCycle := hc.rotate hx
  have hlen : 3 ≤ cr.length := hcr.three_le_length
  have ha1 : roseGraph.Adj x (cr.getVert 1) := by
    have := cr.adj_getVert_succ (i := 0) (by omega)
    simpa [Walk.getVert_zero] using this
  have ha2 : roseGraph.Adj x (cr.getVert (cr.length - 1)) := by
    have := cr.adj_getVert_succ (i := cr.length - 1) (by omega)
    have h1 : cr.length - 1 + 1 = cr.length := by omega
    rw [h1, Walk.getVert_length] at this
    exact this.symm
  have hne : cr.getVert 1 ≠ cr.getVert (cr.length - 1) := by
    intro heq
    have hlt1 : 0 < cr.support.tail.length := by simp [Walk.length_support]; omega
    have hlt2 : cr.length - 2 < cr.support.tail.length := by simp [Walk.length_support]; omega
    have hget1 : cr.support.tail[0]'hlt1 = cr.getVert 1 := by
      rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem cr (by omega)]
    have hget2 : cr.support.tail[cr.length - 2]'hlt2 = cr.getVert (cr.length - 1) := by
      rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem cr (by omega)]
      have : cr.length - 2 + 1 = cr.length - 1 := by omega
      rw [this]
    have hinj := (List.nodup_iff_injective_getElem.mp hcr.support_nodup)
      (a₁ := ⟨0, hlt1⟩) (a₂ := ⟨cr.length - 2, hlt2⟩)
      (show cr.support.tail[0]'hlt1 = cr.support.tail[cr.length - 2]'hlt2 by
        rw [hget1, hget2, heq])
    have : 0 = cr.length - 2 := congrArg Fin.val hinj
    omega
  have hedge : ∀ k (hk : k < cr.edges.length),
      s(cr.getVert k, cr.getVert (k + 1)) ∈ c.edges := by
    intro k hk
    have hlen_e : k < cr.length := by simpa [Walk.length_edges] using hk
    have hm : cr.edges[k]'hk ∈ cr.edges := List.getElem_mem hk
    have hget : cr.edges[k]'hk = s(cr.getVert k, cr.getVert (k + 1)) := by
      simp only [Walk.edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail,
        Walk.getVert_eq_support_getElem cr (by omega : k ≤ cr.length),
        Walk.getVert_eq_support_getElem cr (by omega : k + 1 ≤ cr.length)]
    rw [hget] at hm
    exact (c.rotate_edges x hx).mem_iff.mp hm
  have he1 : s(x, cr.getVert 1) ∈ c.edges := by
    have := hedge 0 (by simp [Walk.length_edges]; omega)
    rwa [Walk.getVert_zero] at this
  have he2 : s(x, cr.getVert (cr.length - 1)) ∈ c.edges := by
    have := hedge (cr.length - 1) (by simp [Walk.length_edges]; omega)
    have h1 : cr.length - 1 + 1 = cr.length := by omega
    rw [h1, Walk.getVert_length, Sym2.eq_swap] at this
    exact this
  refine ⟨cr.getVert 1, cr.getVert (cr.length - 1), hne, ha1, ha2,
    (c.mem_support_rotate_iff x hx).mp (cr.getVert_mem_support 1),
    (c.mem_support_rotate_iff x hx).mp (cr.getVert_mem_support (cr.length - 1)), he1, he2⟩

private lemma not_mem_cycle_s3_tail {u : RoseVert} (c : roseGraph.Walk u u) (hc : c.IsCycle)
    (p : Fin 27) (a : Fin 3) : ∀ (m : ℕ) (hm : m < 55),
      RoseVert.s3 p (.tail a ⟨54 - m, by omega⟩) ∉ c.support := by
  intro m
  induction m with
  | zero =>
    intro _ hmem
    obtain ⟨y₁, y₂, hne, ha1, ha2, -, -, -, -⟩ := exists_two_adj_in_cycle c hc hmem
    have huniq : ∀ y, roseGraph.Adj (.s3 p (.tail a ⟨54, by decide⟩)) y →
        y = .s3 p (.tail a ⟨53, by decide⟩) := by
      intro y hy
      cases y with
      | hub => exact False.elim hy
      | s3 q v =>
        rcases hy with ⟨rfl, hv⟩
        cases v with
        | cyc k => rcases hv with ⟨h0, _⟩; simp at h0
        | tail a' d' =>
          rcases hv with ⟨rfl, hd⟩
          dsimp only [Fin.val_mk] at hd
          have := d'.isLt
          congr 2; exact Fin.ext (by dsimp; omega)
      | s1 _ _ => exact False.elim hy
    exact hne ((huniq y₁ ha1).trans (huniq y₂ ha2).symm)
  | succ m ih =>
    intro hm hmem
    obtain ⟨y₁, y₂, hne, ha1, ha2, hm1, hm2, -, -⟩ := exists_two_adj_in_cycle c hc hmem
    have hno_next := ih (by omega)
    have huniq : ∀ y, roseGraph.Adj (.s3 p (.tail a ⟨54 - (m + 1), by omega⟩)) y → y ∈ c.support →
        y = if h53 : m = 53 then .s3 p (.cyc ⟨s3Attach a - 1, by fin_cases a <;> decide⟩)
            else .s3 p (.tail a ⟨54 - (m + 2), by omega⟩) := by
      intro y hy hym
      cases y with
      | hub => exact False.elim hy
      | s3 q v =>
        rcases hy with ⟨rfl, hv⟩
        cases v with
        | cyc k =>
          rcases hv with ⟨hd0, hk⟩
          dsimp only [Fin.val_mk] at hd0
          have hm53 : m = 53 := by omega
          simp only [hm53, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp; omega)
        | tail a' d' =>
          rcases hv with ⟨rfl, hd⟩
          dsimp only [Fin.val_mk] at hd
          have hne_up : d'.val ≠ 54 - m := by
            intro heq
            have hEq : d' = ⟨54 - m, by omega⟩ := Fin.ext heq
            exact hno_next (hEq ▸ hym)
          have hlt : d'.val = 54 - (m + 2) ∧ m ≠ 53 := by omega
          simp only [hlt.2, ↓reduceDIte]
          congr 2; exact Fin.ext hlt.1
      | s1 _ _ => exact False.elim hy
    exact hne ((huniq y₁ ha1 hm1).trans (huniq y₂ ha2 hm2).symm)

private lemma not_mem_cycle_s1_tail {u : RoseVert} (c : roseGraph.Walk u u) (hc : c.IsCycle)
    (p : Fin 91) : ∀ (m : ℕ) (hm : m < 55),
      RoseVert.s1 p (.tail ⟨54 - m, by omega⟩) ∉ c.support := by
  intro m
  induction m with
  | zero =>
    intro _ hmem
    obtain ⟨y₁, y₂, hne, ha1, ha2, -, -, -, -⟩ := exists_two_adj_in_cycle c hc hmem
    have huniq : ∀ y, roseGraph.Adj (.s1 p (.tail ⟨54, by decide⟩)) y →
        y = .s1 p (.tail ⟨53, by decide⟩) := by
      intro y hy
      cases y with
      | hub => exact False.elim hy
      | s3 _ _ => exact False.elim hy
      | s1 q v =>
        rcases hy with ⟨rfl, hv⟩
        cases v with
        | cyc k => rcases hv with ⟨h0, _⟩; simp at h0
        | tail d' =>
          rw [s1AdjLocal_tail_tail] at hv
          dsimp only [Fin.val_mk] at hv
          have := d'.isLt
          congr 2; exact Fin.ext (by dsimp; omega)
    exact hne ((huniq y₁ ha1).trans (huniq y₂ ha2).symm)
  | succ m ih =>
    intro hm hmem
    obtain ⟨y₁, y₂, hne, ha1, ha2, hm1, hm2, -, -⟩ := exists_two_adj_in_cycle c hc hmem
    have hno_next := ih (by omega)
    have huniq : ∀ y, roseGraph.Adj (.s1 p (.tail ⟨54 - (m + 1), by omega⟩)) y → y ∈ c.support →
        y = if h53 : m = 53 then .s1 p (.cyc ⟨337, by decide⟩)
            else .s1 p (.tail ⟨54 - (m + 2), by omega⟩) := by
      intro y hy hym
      cases y with
      | hub => exact False.elim hy
      | s3 _ _ => exact False.elim hy
      | s1 q v =>
        rcases hy with ⟨rfl, hv⟩
        cases v with
        | cyc k =>
          rcases hv with ⟨hd0, hk⟩
          dsimp only [Fin.val_mk] at hd0
          have hm53 : m = 53 := by omega
          simp only [hm53, ↓reduceDIte]
          congr 2; exact Fin.ext (by dsimp; omega)
        | tail d' =>
          rw [s1AdjLocal_tail_tail] at hv
          dsimp only [Fin.val_mk] at hv
          have hne_up : d'.val ≠ 54 - m := by
            intro heq
            have hEq : d' = ⟨54 - m, by omega⟩ := Fin.ext heq
            exact hno_next (hEq ▸ hym)
          have hlt : d'.val = 54 - (m + 2) ∧ m ≠ 53 := by omega
          simp only [hlt.2, ↓reduceDIte]
          congr 2; exact Fin.ext hlt.1
    exact hne ((huniq y₁ ha1 hm1).trans (huniq y₂ ha2 hm2).symm)

theorem rose_isCactus : IsCactus roseGraph := by
  rw [isCactus_iff]
  intro u₁ u₂ c₁ c₂ hc₁ hc₂ hne_edges
  -- Every simple cycle `c` in `roseGraph` is wholly contained in a single petal's cycle (+ `hub`),
  -- and contains ALL edges of that petal's cycle!
  have hclassify : ∀ {u} (c : roseGraph.Walk u u), c.IsCycle →
      (∃ p : Fin 27,
        (∀ x ∈ c.support, x = .hub ∨ ∃ k : Fin 1351, x = .s3 p (.cyc k)) ∧
        {e : Sym2 RoseVert | e ∈ c.edges} =
          {e | e = s(.hub, .s3 p (.cyc ⟨0, by decide⟩)) ∨
               e = s(.hub, .s3 p (.cyc ⟨1350, by decide⟩)) ∨
               ∃ k : Fin 1350, e = s(.s3 p (.cyc ⟨k.val, by omega⟩),
                                     .s3 p (.cyc ⟨k.val + 1, by omega⟩))}) ∨
      (∃ p : Fin 91,
        (∀ x ∈ c.support, x = .hub ∨ ∃ k : Fin 675, x = .s1 p (.cyc k)) ∧
        {e : Sym2 RoseVert | e ∈ c.edges} =
          {e | e = s(.hub, .s1 p (.cyc ⟨0, by decide⟩)) ∨
               e = s(.hub, .s1 p (.cyc ⟨674, by decide⟩)) ∨
               ∃ k : Fin 674, e = s(.s1 p (.cyc ⟨k.val, by omega⟩),
                                     .s1 p (.cyc ⟨k.val + 1, by omega⟩))}) := by
    intro u c hc
    have hno_s3t : ∀ p a d, RoseVert.s3 p (.tail a d) ∉ c.support := fun p a d ↦ by
      have h := not_mem_cycle_s3_tail c hc p a (54 - d.val) (by omega)
      have heq : (⟨54 - (54 - d.val), by omega⟩ : Fin 55) = d := Fin.ext (by dsimp; omega)
      rwa [heq] at h
    have hno_s1t : ∀ p d, RoseVert.s1 p (.tail d) ∉ c.support := fun p d ↦ by
      have h := not_mem_cycle_s1_tail c hc p (54 - d.val) (by omega)
      have heq : (⟨54 - (54 - d.val), by omega⟩ : Fin 55) = d := Fin.ext (by dsimp; omega)
      rwa [heq] at h
    -- Pick a non-hub vertex in `c.support` (exists since `c.length ≥ 3`).
    have hnonhub : ∃ w ∈ c.support, w ≠ .hub := by
      by_cases hu : u = .hub
      · have hlen := hc.three_le_length
        have ha : roseGraph.Adj u (c.getVert 1) := by
          have := c.adj_getVert_succ (i := 0) (by omega)
          simpa [Walk.getVert_zero] using this
        refine ⟨c.getVert 1, c.getVert_mem_support 1, fun h ↦ ?_⟩
        subst hu
        rw [h] at ha
        exact roseGraph.loopless.irrefl .hub ha
      · exact ⟨u, c.start_mem_support, hu⟩
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := hnonhub
    -- Helper: if `s3 p (.cyc k) ∈ c.support`, both its cycle neighbors lie in `c.support` and
    -- edges!
    have hs3_step : ∀ (p : Fin 27) (k : Fin 1351), RoseVert.s3 p (.cyc k) ∈ c.support →
        let prev : RoseVert := if hk : k.val = 0 then .hub else .s3 p (.cyc ⟨k.val - 1, by omega⟩)
        let next : RoseVert :=
          if hk : k.val = 1350 then .hub else .s3 p (.cyc ⟨k.val + 1, by omega⟩)
        prev ∈ c.support ∧ next ∈ c.support ∧
          s(.s3 p (.cyc k), prev) ∈ c.edges ∧ s(.s3 p (.cyc k), next) ∈ c.edges := by
      intro p k hk
      dsimp only
      obtain ⟨y₁, y₂, hne, ha1, ha2, hm1, hm2, he1, he2⟩ := exists_two_adj_in_cycle c hc hk
      have hnb : ∀ y, roseGraph.Adj (.s3 p (.cyc k)) y → y ∈ c.support →
          y = (if hk0 : k.val = 0 then .hub else .s3 p (.cyc ⟨k.val - 1, by omega⟩)) ∨
          y = (if hk1 : k.val = 1350 then .hub else .s3 p (.cyc ⟨k.val + 1, by omega⟩)) := by
        intro y hy hym
        cases y with
        | hub =>
          rcases hy with h0 | h1
          · left; simp [h0]
          · right; simp [h1]
        | s3 q v =>
          rcases hy with ⟨rfl, hv⟩
          cases v with
          | cyc k' =>
            rcases hv with hlt | hgt
            · right
              have hk1350 : k.val ≠ 1350 := by omega
              simp only [hk1350, ↓reduceDIte]
              congr 2; exact Fin.ext hlt.symm
            · left
              have hk0 : k.val ≠ 0 := by omega
              simp only [hk0, ↓reduceDIte]
              congr 2; exact Fin.ext (by dsimp; omega)
          | tail a d => exact absurd hym (hno_s3t p a d)
        | s1 _ _ => exact False.elim hy
      rcases hnb y₁ ha1 hm1 with h1 | h1 <;> rcases hnb y₂ ha2 hm2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact ⟨h1 ▸ hm1, h2 ▸ hm2, h1 ▸ he1, h2 ▸ he2⟩
      · exact ⟨h2 ▸ hm2, h1 ▸ hm1, h2 ▸ he2, h1 ▸ he1⟩
      · exact absurd (h1.trans h2.symm) hne
    have hs1_step : ∀ (p : Fin 91) (k : Fin 675), RoseVert.s1 p (.cyc k) ∈ c.support →
        let prev : RoseVert := if hk : k.val = 0 then .hub else .s1 p (.cyc ⟨k.val - 1, by omega⟩)
        let next : RoseVert :=
          if hk : k.val = 674 then .hub else .s1 p (.cyc ⟨k.val + 1, by omega⟩)
        prev ∈ c.support ∧ next ∈ c.support ∧
          s(.s1 p (.cyc k), prev) ∈ c.edges ∧ s(.s1 p (.cyc k), next) ∈ c.edges := by
      intro p k hk
      dsimp only
      obtain ⟨y₁, y₂, hne, ha1, ha2, hm1, hm2, he1, he2⟩ := exists_two_adj_in_cycle c hc hk
      have hnb : ∀ y, roseGraph.Adj (.s1 p (.cyc k)) y → y ∈ c.support →
          y = (if hk0 : k.val = 0 then .hub else .s1 p (.cyc ⟨k.val - 1, by omega⟩)) ∨
          y = (if hk1 : k.val = 674 then .hub else .s1 p (.cyc ⟨k.val + 1, by omega⟩)) := by
        intro y hy hym
        cases y with
        | hub =>
          rcases hy with h0 | h1
          · left; simp [h0]
          · right; simp [h1]
        | s3 _ _ => exact False.elim hy
        | s1 q v =>
          rcases hy with ⟨rfl, hv⟩
          cases v with
          | cyc k' =>
            rcases hv with hlt | hgt
            · right
              have hk674 : k.val ≠ 674 := by omega
              simp only [hk674, ↓reduceDIte]
              congr 2; exact Fin.ext hlt.symm
            · left
              have hk0 : k.val ≠ 0 := by omega
              simp only [hk0, ↓reduceDIte]
              congr 2; exact Fin.ext (by dsimp; omega)
          | tail d => exact absurd hym (hno_s1t p d)
      rcases hnb y₁ ha1 hm1 with h1 | h1 <;> rcases hnb y₂ ha2 hm2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · exact ⟨h1 ▸ hm1, h2 ▸ hm2, h1 ▸ he1, h2 ▸ he2⟩
      · exact ⟨h2 ▸ hm2, h1 ▸ hm1, h2 ▸ he2, h1 ▸ he1⟩
      · exact absurd (h1.trans h2.symm) hne
    -- Split on which petal `w₀` belongs to.
    cases w₀ with
    | hub => exact absurd rfl hw₀_ne
    | s3 p v =>
      cases v with
      | tail a d => exact absurd hw₀_mem (hno_s3t p a d)
      | cyc k₀ =>
        -- Propagate forward and backward along `p`'s cycle to see ALL `1351` vertices + `hub`!
        have hfwd : ∀ (m : ℕ) (hm : k₀.val + m < 1351),
            RoseVert.s3 p (.cyc ⟨k₀.val + m, hm⟩) ∈ c.support := by
          intro m
          induction m with
          | zero => intro _; simpa using hw₀_mem
          | succ m ih =>
            intro hm
            have h := (hs3_step p ⟨k₀.val + m, by omega⟩ (ih (by omega))).2.1
            have hne : k₀.val + m ≠ 1350 := by omega
            simp only [hne, ↓reduceDIte] at h
            convert h using 3
        have hbwd : ∀ (m : ℕ) (hm : m ≤ k₀.val),
            RoseVert.s3 p (.cyc ⟨k₀.val - m, by omega⟩) ∈ c.support := by
          intro m
          induction m with
          | zero => intro _; simpa using hw₀_mem
          | succ m ih =>
            intro hm
            have h := (hs3_step p ⟨k₀.val - m, by omega⟩ (ih (by omega))).1
            have hne : k₀.val - m ≠ 0 := by omega
            have hsub : k₀.val - m - 1 = k₀.val - (m + 1) := by omega
            simpa [hne, hsub] using h
        have hall_k : ∀ k : Fin 1351, RoseVert.s3 p (.cyc k) ∈ c.support := by
          intro k
          by_cases hle : k₀.val ≤ k.val
          · have h := hfwd (k.val - k₀.val) (by omega)
            have heq : (⟨k₀.val + (k.val - k₀.val), by omega⟩ : Fin 1351) = k :=
              Fin.ext (by dsimp; omega)
            rwa [heq] at h
          · have h := hbwd (k₀.val - k.val) (by omega)
            have heq : (⟨k₀.val - (k₀.val - k.val), by omega⟩ : Fin 1351) = k :=
              Fin.ext (by dsimp; omega)
            rwa [heq] at h
        have hhub_mem : RoseVert.hub ∈ c.support := by
          have := (hs3_step p ⟨0, by decide⟩ (hall_k ⟨0, by decide⟩)).1
          simpa using this
        -- Every vertex of `c` must be `hub` or in `s3 p (.cyc _)`: otherwise rotating `c` to `hub`
        -- would give 3 distinct incident edges at `hub` (or visit `hub` twice in
        -- `cr.support.tail`)!
        have hall_sub : ∀ x ∈ c.support, x = .hub ∨ ∃ k : Fin 1351, x = .s3 p (.cyc k) := by
          intro x hx
          by_contra hnot
          -- Walk from `x` to `hub` along `c.rotate x hx` — actually simpler: every non-`s3 p`
          -- vertex in `c.support` is in some other petal `p'`, so that petal's `0`-vertex is ALSO
          -- incident to `hub` in `c.edges`, giving 3 distinct edges incident to `hub` in `c.edges`!
          have hthree : ∃ y₃ : RoseVert, y₃ ≠ .s3 p (.cyc ⟨0, by decide⟩) ∧
              y₃ ≠ .s3 p (.cyc ⟨1350, by decide⟩) ∧ s(.hub, y₃) ∈ c.edges := by
            cases x with
            | hub => exact False.elim (hnot (Or.inl rfl))
            | s3 q v =>
              cases v with
              | tail a d => exact absurd hx (hno_s3t q a d)
              | cyc kq =>
                have hqp : q ≠ p := fun h ↦ hnot (Or.inr ⟨kq, by rw [h]⟩)
                have hq0 : RoseVert.s3 q (.cyc ⟨0, by decide⟩) ∈ c.support := by
                  have hb : ∀ (m : ℕ) (hm : m ≤ kq.val),
                      RoseVert.s3 q (.cyc ⟨kq.val - m, by omega⟩) ∈ c.support := by
                    intro m
                    induction m with
                    | zero => intro _; simpa using hx
                    | succ m ih =>
                      intro hm
                      have h := (hs3_step q ⟨kq.val - m, by omega⟩ (ih (by omega))).1
                      have hne : kq.val - m ≠ 0 := by omega
                      have hsub : kq.val - m - 1 = kq.val - (m + 1) := by omega
                      simpa [hne, hsub] using h
                  have h := hb kq.val le_rfl
                  have heq : (⟨kq.val - kq.val, by omega⟩ : Fin 1351) = ⟨0, by decide⟩ :=
                    Fin.ext (by dsimp; omega)
                  rwa [heq] at h
                have heq0 := (hs3_step q ⟨0, by decide⟩ hq0).2.2.1
                simp only [↓reduceDIte, Sym2.eq_swap] at heq0
                exact ⟨.s3 q (.cyc ⟨0, by decide⟩), by simp [hqp], by simp [hqp], heq0⟩
            | s1 q v =>
              cases v with
              | tail d => exact absurd hx (hno_s1t q d)
              | cyc kq =>
                have hq0 : RoseVert.s1 q (.cyc ⟨0, by decide⟩) ∈ c.support := by
                  have hb : ∀ (m : ℕ) (hm : m ≤ kq.val),
                      RoseVert.s1 q (.cyc ⟨kq.val - m, by omega⟩) ∈ c.support := by
                    intro m
                    induction m with
                    | zero => intro _; simpa using hx
                    | succ m ih =>
                      intro hm
                      have h := (hs1_step q ⟨kq.val - m, by omega⟩ (ih (by omega))).1
                      have hne : kq.val - m ≠ 0 := by omega
                      have hsub : kq.val - m - 1 = kq.val - (m + 1) := by omega
                      simpa [hne, hsub] using h
                  have h := hb kq.val le_rfl
                  have heq : (⟨kq.val - kq.val, by omega⟩ : Fin 675) = ⟨0, by decide⟩ :=
                    Fin.ext (by dsimp; omega)
                  rwa [heq] at h
                have heq0 := (hs1_step q ⟨0, by decide⟩ hq0).2.2.1
                simp only [↓reduceDIte, Sym2.eq_swap] at heq0
                exact ⟨.s1 q (.cyc ⟨0, by decide⟩), by simp, by simp, heq0⟩
          obtain ⟨y₃, hy3a, hy3b, hy3e⟩ := hthree
          -- In any cycle `c`, the ONLY edges incident to `hub` are `s(hub, cr.getVert 1)` and
          -- `s(hub, cr.getVert (cr.length - 1))` where `cr = c.rotate hub hhub_mem`!
          let cr := c.rotate .hub hhub_mem
          have hcr : cr.IsCycle := hc.rotate hhub_mem
          have hlen := hcr.three_le_length
          have hinc : ∀ z, s(.hub, z) ∈ c.edges →
              z = cr.getVert 1 ∨ z = cr.getVert (cr.length - 1) := by
            intro z hz
            have hzr : s(.hub, z) ∈ cr.edges := (c.rotate_edges .hub hhub_mem).mem_iff.mpr hz
            obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hzr
            have hi_len : i < cr.length := by simpa [Walk.length_edges] using hi_lt
            have hget : cr.edges[i]'hi_lt = s(cr.getVert i, cr.getVert (i + 1)) := by
              simp only [Walk.edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail,
                Walk.getVert_eq_support_getElem cr (by omega : i ≤ cr.length),
                Walk.getVert_eq_support_getElem cr (by omega : i + 1 ≤ cr.length)]
            rw [hget, Sym2.eq_iff] at hi_eq
            have hhub_idx : ∀ j, j ≤ cr.length → cr.getVert j = .hub → j = 0 ∨ j = cr.length := by
              intro j hj hjh
              by_cases hj0 : j = 0
              · exact Or.inl hj0
              · right
                have hlt_j : j - 1 < cr.support.tail.length := by simp [Walk.length_support]; omega
                have hlt_l : cr.length - 1 < cr.support.tail.length := by
                  simp [Walk.length_support]; omega
                have hg1 : cr.support.tail[j - 1]'hlt_j = .hub := by
                  rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem cr (by omega)]
                  have : j - 1 + 1 = j := by omega
                  rw [this, hjh]
                have hg2 : cr.support.tail[cr.length - 1]'hlt_l = .hub := by
                  rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem cr (by omega)]
                  have : cr.length - 1 + 1 = cr.length := by omega
                  rw [this, Walk.getVert_length]
                have hinj := (List.nodup_iff_injective_getElem.mp hcr.support_nodup)
                  (a₁ := ⟨j - 1, hlt_j⟩) (a₂ := ⟨cr.length - 1, hlt_l⟩)
                  (show cr.support.tail[j - 1]'hlt_j = cr.support.tail[cr.length - 1]'hlt_l by
                    rw [hg1, hg2])
                have : j - 1 = cr.length - 1 := congrArg Fin.val hinj
                omega
            rcases hi_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hhub_idx i (by omega) h1 with rfl | hEq
              · left; exact h2.symm
              · omega
            · rcases hhub_idx (i + 1) (by omega) h2 with hEq | hEq
              · omega
              · right; have : i = cr.length - 1 := by omega
                rw [← h1, this]
          have he_a : s(.hub, .s3 p (.cyc ⟨0, by decide⟩)) ∈ c.edges := by
            have := (hs3_step p ⟨0, by decide⟩ (hall_k ⟨0, by decide⟩)).2.2.1
            simpa [Sym2.eq_swap] using this
          have he_b : s(.hub, .s3 p (.cyc ⟨1350, by decide⟩)) ∈ c.edges := by
            have := (hs3_step p ⟨1350, by decide⟩ (hall_k ⟨1350, by decide⟩)).2.2.2
            simpa [Sym2.eq_swap] using this
          have hab_ne : RoseVert.s3 p (.cyc ⟨0, by decide⟩) ≠ .s3 p (.cyc ⟨1350, by decide⟩) :=
            fun h ↦ absurd (congrArg Fin.val (S3Local.cyc.inj (RoseVert.s3.inj h).2)) (by decide)
          rcases hinc _ he_a with ha | ha <;> rcases hinc _ he_b with hb | hb <;>
            rcases hinc _ hy3e with hc3 | hc3
          · exact hab_ne (ha.trans hb.symm)
          · exact hab_ne (ha.trans hb.symm)
          · exact hy3a (hc3.trans ha.symm)
          · exact hy3b (hc3.trans hb.symm)
          · exact hy3b (hc3.trans hb.symm)
          · exact hy3a (hc3.trans ha.symm)
          · exact hab_ne (ha.trans hb.symm)
          · exact hab_ne (ha.trans hb.symm)
        left
        refine ⟨p, hall_sub, ?_⟩
        ext e
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro he
          induction e using Sym2.ind with
          | _ a b =>
            have hadj := c.adj_of_mem_edges he
            have ha := hall_sub a (c.fst_mem_support_of_mem_edges he)
            have hb := hall_sub b (c.snd_mem_support_of_mem_edges he)
            rcases ha with rfl | ⟨ka, rfl⟩
            · rcases hb with rfl | ⟨kb, rfl⟩
              · exact False.elim (roseGraph.loopless.irrefl _ hadj)
              · rcases hadj with h0 | h1
                · have hkb : kb = ⟨0, by decide⟩ := Fin.ext h0
                  left; subst hkb; rfl
                · have hkb : kb = ⟨1350, by decide⟩ := Fin.ext h1
                  right; left; subst hkb; rfl
            · rcases hb with rfl | ⟨kb, rfl⟩
              · rcases hadj with h0 | h1
                · have hka : ka = ⟨0, by decide⟩ := Fin.ext h0
                  left; subst hka; exact Sym2.eq_swap
                · have hka : ka = ⟨1350, by decide⟩ := Fin.ext h1
                  right; left; subst hka; exact Sym2.eq_swap
              · right; right
                rcases hadj.2 with hlt | hgt
                · refine ⟨⟨ka.val, by omega⟩, ?_⟩
                  have hkb : kb = ⟨ka.val + 1, by omega⟩ := Fin.ext hlt.symm
                  exact congrArg (fun z ↦ s(RoseVert.s3 p (.cyc ka), RoseVert.s3 p (.cyc z))) hkb
                · refine ⟨⟨kb.val, by omega⟩, ?_⟩
                  have hka : ka = ⟨kb.val + 1, by omega⟩ := Fin.ext hgt.symm
                  exact (congrArg
                    (fun z ↦ s(RoseVert.s3 p (.cyc z), RoseVert.s3 p (.cyc kb))) hka).trans
                    Sym2.eq_swap
        · intro he
          rcases he with rfl | rfl | ⟨k, rfl⟩
          · have := (hs3_step p ⟨0, by decide⟩ (hall_k ⟨0, by decide⟩)).2.2.1
            simpa [Sym2.eq_swap] using this
          · have := (hs3_step p ⟨1350, by decide⟩ (hall_k ⟨1350, by decide⟩)).2.2.2
            simpa [Sym2.eq_swap] using this
          · have := (hs3_step p ⟨k.val, by omega⟩ (hall_k ⟨k.val, by omega⟩)).2.2.2
            have hne : k.val ≠ 1350 := by omega
            simpa [hne] using this
    | s1 p v =>
      cases v with
      | tail d => exact absurd hw₀_mem (hno_s1t p d)
      | cyc k₀ =>
        have hfwd : ∀ (m : ℕ) (hm : k₀.val + m < 675),
            RoseVert.s1 p (.cyc ⟨k₀.val + m, hm⟩) ∈ c.support := by
          intro m
          induction m with
          | zero => intro _; simpa using hw₀_mem
          | succ m ih =>
            intro hm
            have h := (hs1_step p ⟨k₀.val + m, by omega⟩ (ih (by omega))).2.1
            have hne : k₀.val + m ≠ 674 := by omega
            simp only [hne, ↓reduceDIte] at h
            convert h using 3
        have hbwd : ∀ (m : ℕ) (hm : m ≤ k₀.val),
            RoseVert.s1 p (.cyc ⟨k₀.val - m, by omega⟩) ∈ c.support := by
          intro m
          induction m with
          | zero => intro _; simpa using hw₀_mem
          | succ m ih =>
            intro hm
            have h := (hs1_step p ⟨k₀.val - m, by omega⟩ (ih (by omega))).1
            have hne : k₀.val - m ≠ 0 := by omega
            have hsub : k₀.val - m - 1 = k₀.val - (m + 1) := by omega
            simpa [hne, hsub] using h
        have hall_k : ∀ k : Fin 675, RoseVert.s1 p (.cyc k) ∈ c.support := by
          intro k
          by_cases hle : k₀.val ≤ k.val
          · have h := hfwd (k.val - k₀.val) (by omega)
            have heq : (⟨k₀.val + (k.val - k₀.val), by omega⟩ : Fin 675) = k :=
              Fin.ext (by dsimp; omega)
            rwa [heq] at h
          · have h := hbwd (k₀.val - k.val) (by omega)
            have heq : (⟨k₀.val - (k₀.val - k.val), by omega⟩ : Fin 675) = k :=
              Fin.ext (by dsimp; omega)
            rwa [heq] at h
        have hhub_mem : RoseVert.hub ∈ c.support := by
          have := (hs1_step p ⟨0, by decide⟩ (hall_k ⟨0, by decide⟩)).1
          simpa using this
        have hall_sub : ∀ x ∈ c.support, x = .hub ∨ ∃ k : Fin 675, x = .s1 p (.cyc k) := by
          intro x hx
          by_contra hnot
          have hthree : ∃ y₃ : RoseVert, y₃ ≠ .s1 p (.cyc ⟨0, by decide⟩) ∧
              y₃ ≠ .s1 p (.cyc ⟨674, by decide⟩) ∧ s(.hub, y₃) ∈ c.edges := by
            cases x with
            | hub => exact False.elim (hnot (Or.inl rfl))
            | s3 q v =>
              cases v with
              | tail a d => exact absurd hx (hno_s3t q a d)
              | cyc kq =>
                have hq0 : RoseVert.s3 q (.cyc ⟨0, by decide⟩) ∈ c.support := by
                  have hb : ∀ (m : ℕ) (hm : m ≤ kq.val),
                      RoseVert.s3 q (.cyc ⟨kq.val - m, by omega⟩) ∈ c.support := by
                    intro m
                    induction m with
                    | zero => intro _; simpa using hx
                    | succ m ih =>
                      intro hm
                      have h := (hs3_step q ⟨kq.val - m, by omega⟩ (ih (by omega))).1
                      have hne : kq.val - m ≠ 0 := by omega
                      have hsub : kq.val - m - 1 = kq.val - (m + 1) := by omega
                      simpa [hne, hsub] using h
                  have h := hb kq.val le_rfl
                  have heq : (⟨kq.val - kq.val, by omega⟩ : Fin 1351) = ⟨0, by decide⟩ :=
                    Fin.ext (by dsimp; omega)
                  rwa [heq] at h
                have heq0 := (hs3_step q ⟨0, by decide⟩ hq0).2.2.1
                simp only [↓reduceDIte, Sym2.eq_swap] at heq0
                exact ⟨.s3 q (.cyc ⟨0, by decide⟩), by simp, by simp, heq0⟩
            | s1 q v =>
              cases v with
              | tail d => exact absurd hx (hno_s1t q d)
              | cyc kq =>
                have hqp : q ≠ p := fun h ↦ hnot (Or.inr ⟨kq, by rw [h]⟩)
                have hq0 : RoseVert.s1 q (.cyc ⟨0, by decide⟩) ∈ c.support := by
                  have hb : ∀ (m : ℕ) (hm : m ≤ kq.val),
                      RoseVert.s1 q (.cyc ⟨kq.val - m, by omega⟩) ∈ c.support := by
                    intro m
                    induction m with
                    | zero => intro _; simpa using hx
                    | succ m ih =>
                      intro hm
                      have h := (hs1_step q ⟨kq.val - m, by omega⟩ (ih (by omega))).1
                      have hne : kq.val - m ≠ 0 := by omega
                      have hsub : kq.val - m - 1 = kq.val - (m + 1) := by omega
                      simpa [hne, hsub] using h
                  have h := hb kq.val le_rfl
                  have heq : (⟨kq.val - kq.val, by omega⟩ : Fin 675) = ⟨0, by decide⟩ :=
                    Fin.ext (by dsimp; omega)
                  rwa [heq] at h
                have heq0 := (hs1_step q ⟨0, by decide⟩ hq0).2.2.1
                simp only [↓reduceDIte, Sym2.eq_swap] at heq0
                exact ⟨.s1 q (.cyc ⟨0, by decide⟩), by simp [hqp], by simp [hqp], heq0⟩
          obtain ⟨y₃, hy3a, hy3b, hy3e⟩ := hthree
          let cr := c.rotate .hub hhub_mem
          have hcr : cr.IsCycle := hc.rotate hhub_mem
          have hlen := hcr.three_le_length
          have hinc : ∀ z, s(.hub, z) ∈ c.edges →
              z = cr.getVert 1 ∨ z = cr.getVert (cr.length - 1) := by
            intro z hz
            have hzr : s(.hub, z) ∈ cr.edges := (c.rotate_edges .hub hhub_mem).mem_iff.mpr hz
            obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hzr
            have hi_len : i < cr.length := by simpa [Walk.length_edges] using hi_lt
            have hget : cr.edges[i]'hi_lt = s(cr.getVert i, cr.getVert (i + 1)) := by
              simp only [Walk.edges_eq_zipWith_support, List.getElem_zipWith, List.getElem_tail,
                Walk.getVert_eq_support_getElem cr (by omega : i ≤ cr.length),
                Walk.getVert_eq_support_getElem cr (by omega : i + 1 ≤ cr.length)]
            rw [hget, Sym2.eq_iff] at hi_eq
            have hhub_idx : ∀ j, j ≤ cr.length → cr.getVert j = .hub → j = 0 ∨ j = cr.length := by
              intro j hj hjh
              by_cases hj0 : j = 0
              · exact Or.inl hj0
              · right
                have hlt_j : j - 1 < cr.support.tail.length := by simp [Walk.length_support]; omega
                have hlt_l : cr.length - 1 < cr.support.tail.length := by
                  simp [Walk.length_support]; omega
                have hg1 : cr.support.tail[j - 1]'hlt_j = .hub := by
                  rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem cr (by omega)]
                  have : j - 1 + 1 = j := by omega
                  rw [this, hjh]
                have hg2 : cr.support.tail[cr.length - 1]'hlt_l = .hub := by
                  rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem cr (by omega)]
                  have : cr.length - 1 + 1 = cr.length := by omega
                  rw [this, Walk.getVert_length]
                have hinj := (List.nodup_iff_injective_getElem.mp hcr.support_nodup)
                  (a₁ := ⟨j - 1, hlt_j⟩) (a₂ := ⟨cr.length - 1, hlt_l⟩)
                  (show cr.support.tail[j - 1]'hlt_j = cr.support.tail[cr.length - 1]'hlt_l by
                    rw [hg1, hg2])
                have : j - 1 = cr.length - 1 := congrArg Fin.val hinj
                omega
            rcases hi_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rcases hhub_idx i (by omega) h1 with rfl | hEq
              · left; exact h2.symm
              · omega
            · rcases hhub_idx (i + 1) (by omega) h2 with hEq | hEq
              · omega
              · right; have : i = cr.length - 1 := by omega
                rw [← h1, this]
          have he_a : s(.hub, .s1 p (.cyc ⟨0, by decide⟩)) ∈ c.edges := by
            have := (hs1_step p ⟨0, by decide⟩ (hall_k ⟨0, by decide⟩)).2.2.1
            simpa [Sym2.eq_swap] using this
          have he_b : s(.hub, .s1 p (.cyc ⟨674, by decide⟩)) ∈ c.edges := by
            have := (hs1_step p ⟨674, by decide⟩ (hall_k ⟨674, by decide⟩)).2.2.2
            simpa [Sym2.eq_swap] using this
          have hab_ne : RoseVert.s1 p (.cyc ⟨0, by decide⟩) ≠ .s1 p (.cyc ⟨674, by decide⟩) :=
            fun h ↦ absurd (congrArg Fin.val (S1Local.cyc.inj (RoseVert.s1.inj h).2)) (by decide)
          rcases hinc _ he_a with ha | ha <;> rcases hinc _ he_b with hb | hb <;>
            rcases hinc _ hy3e with hc3 | hc3
          · exact hab_ne (ha.trans hb.symm)
          · exact hab_ne (ha.trans hb.symm)
          · exact hy3a (hc3.trans ha.symm)
          · exact hy3b (hc3.trans hb.symm)
          · exact hy3b (hc3.trans hb.symm)
          · exact hy3a (hc3.trans ha.symm)
          · exact hab_ne (ha.trans hb.symm)
          · exact hab_ne (ha.trans hb.symm)
        right
        refine ⟨p, hall_sub, ?_⟩
        ext e
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro he
          induction e using Sym2.ind with
          | _ a b =>
            have hadj := c.adj_of_mem_edges he
            have ha := hall_sub a (c.fst_mem_support_of_mem_edges he)
            have hb := hall_sub b (c.snd_mem_support_of_mem_edges he)
            rcases ha with rfl | ⟨ka, rfl⟩
            · rcases hb with rfl | ⟨kb, rfl⟩
              · exact False.elim (roseGraph.loopless.irrefl _ hadj)
              · rcases hadj with h0 | h1
                · have hkb : kb = ⟨0, by decide⟩ := Fin.ext h0
                  left; subst hkb; rfl
                · have hkb : kb = ⟨674, by decide⟩ := Fin.ext h1
                  right; left; subst hkb; rfl
            · rcases hb with rfl | ⟨kb, rfl⟩
              · rcases hadj with h0 | h1
                · have hka : ka = ⟨0, by decide⟩ := Fin.ext h0
                  left; subst hka; exact Sym2.eq_swap
                · have hka : ka = ⟨674, by decide⟩ := Fin.ext h1
                  right; left; subst hka; exact Sym2.eq_swap
              · right; right
                rcases hadj.2 with hlt | hgt
                · refine ⟨⟨ka.val, by omega⟩, ?_⟩
                  have hkb : kb = ⟨ka.val + 1, by omega⟩ := Fin.ext hlt.symm
                  exact congrArg (fun z ↦ s(RoseVert.s1 p (.cyc ka), RoseVert.s1 p (.cyc z))) hkb
                · refine ⟨⟨kb.val, by omega⟩, ?_⟩
                  have hka : ka = ⟨kb.val + 1, by omega⟩ := Fin.ext hgt.symm
                  exact (congrArg
                    (fun z ↦ s(RoseVert.s1 p (.cyc z), RoseVert.s1 p (.cyc kb))) hka).trans
                    Sym2.eq_swap
        · intro he
          rcases he with rfl | rfl | ⟨k, rfl⟩
          · have := (hs1_step p ⟨0, by decide⟩ (hall_k ⟨0, by decide⟩)).2.2.1
            simpa [Sym2.eq_swap] using this
          · have := (hs1_step p ⟨674, by decide⟩ (hall_k ⟨674, by decide⟩)).2.2.2
            simpa [Sym2.eq_swap] using this
          · have := (hs1_step p ⟨k.val, by omega⟩ (hall_k ⟨k.val, by omega⟩)).2.2.2
            have hne : k.val ≠ 674 := by omega
            simpa [hne] using this
  -- Conclude that edge-distinct cycles belong to distinct petals, so they intersect at most at
  -- `hub`!
  rcases hclassify c₁ hc₁ with ⟨p₁, hs₁, he₁⟩ | ⟨p₁, hs₁, he₁⟩ <;>
    rcases hclassify c₂ hc₂ with ⟨p₂, hs₂, he₂⟩ | ⟨p₂, hs₂, he₂⟩
  · have hp : p₁ ≠ p₂ := fun h ↦ hne_edges (by rw [he₁, he₂, h])
    intro x hx y hy
    have hxh : x = .hub := by
      rcases hs₁ x hx.1 with rfl | ⟨k₁, rfl⟩
      · rfl
      · rcases hs₂ _ hx.2 with h | ⟨k₂, h⟩
        · cases h
        · exact absurd (RoseVert.s3.inj h).1 hp
    have hyh : y = .hub := by
      rcases hs₁ y hy.1 with rfl | ⟨k₁, rfl⟩
      · rfl
      · rcases hs₂ _ hy.2 with h | ⟨k₂, h⟩
        · cases h
        · exact absurd (RoseVert.s3.inj h).1 hp
    rw [hxh, hyh]
  · intro x hx y hy
    have hxh : x = .hub := by
      rcases hs₁ x hx.1 with rfl | ⟨k₁, rfl⟩
      · rfl
      · rcases hs₂ _ hx.2 with h | ⟨_, h⟩ <;> cases h
    have hyh : y = .hub := by
      rcases hs₁ y hy.1 with rfl | ⟨k₁, rfl⟩
      · rfl
      · rcases hs₂ _ hy.2 with h | ⟨_, h⟩ <;> cases h
    rw [hxh, hyh]
  · intro x hx y hy
    have hxh : x = .hub := by
      rcases hs₁ x hx.1 with rfl | ⟨k₁, rfl⟩
      · rfl
      · rcases hs₂ _ hx.2 with h | ⟨_, h⟩ <;> cases h
    have hyh : y = .hub := by
      rcases hs₁ y hy.1 with rfl | ⟨k₁, rfl⟩
      · rfl
      · rcases hs₂ _ hy.2 with h | ⟨_, h⟩ <;> cases h
    rw [hxh, hyh]
  · have hp : p₁ ≠ p₂ := fun h ↦ hne_edges (by rw [he₁, he₂, h])
    intro x hx y hy
    have hxh : x = .hub := by
      rcases hs₁ x hx.1 with rfl | ⟨k₁, rfl⟩
      · rfl
      · rcases hs₂ _ hx.2 with h | ⟨k₂, h⟩
        · cases h
        · exact absurd (RoseVert.s1.inj h).1 hp
    have hyh : y = .hub := by
      rcases hs₁ y hy.1 with rfl | ⟨k₁, rfl⟩
      · rfl
      · rcases hs₂ _ hy.2 with h | ⟨k₂, h⟩
        · cases h
        · exact absurd (RoseVert.s1.inj h).1 hp
    rw [hxh, hyh]

/-- `hub` is a cut-vertex of `roseGraph` (witnessing non-vacuity of
`∀ r, roseGraph.IsCutVertex r`). -/
theorem isCutVertex_hub_roseGraph : roseGraph.IsCutVertex .hub := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨.s3 0 (.cyc ⟨0, by decide⟩), .s1 0 (.cyc ⟨0, by decide⟩),
    by simp, by simp, rose_connected.preconnected _ _, fun p ↦ ?_⟩
  have haux : ∀ {u v : RoseVert} (w : roseGraph.Walk u v),
      (∃ p₁ v₁, u = .s3 p₁ v₁) → (∃ p₂ v₂, v = .s1 p₂ v₂) → RoseVert.hub ∈ w.support := by
    intro u v w hu hv
    induction w with
    | nil =>
      obtain ⟨_, _, rfl⟩ := hu
      obtain ⟨_, _, h⟩ := hv
      cases h
    | cons hadj rest ih =>
      rename_i a b c
      obtain ⟨p₁, v₁, rfl⟩ := hu
      cases b with
      | hub => exact List.mem_cons_of_mem _ rest.start_mem_support
      | s3 p' v' => exact List.mem_cons_of_mem _ (ih ⟨p', v', rfl⟩ hv)
      | s1 _ _ => exact False.elim hadj
  exact haux p ⟨0, _, rfl⟩ ⟨0, _, rfl⟩

/-- Non-attachment cycle vertices of `roseGraph` are NOT cut-vertices: deleting such a vertex
still leaves a path from every remaining vertex to `hub` (either forwards or backwards around the
cycle). -/
theorem rose_cutVertex_mem_candidates {v : RoseVert} (hv : roseGraph.IsCutVertex v) :
    v = .hub ∨
    (∃ p a d, v = .s3 p (.tail a d)) ∨
    (∃ p d, v = .s1 p (.tail d)) ∨
    (∃ p : Fin 27, ∃ a : Fin 3, v = .s3 p (.cyc ⟨s3Attach a - 1, by fin_cases a <;> decide⟩)) ∨
    (∃ p : Fin 91, v = .s1 p (.cyc ⟨337, by decide⟩)) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnhub, hns3t, hns1t, hns3a, hns1a⟩ := hnot
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨x, y, hxv, hyv, -, hsep⟩ := hv
  -- Show every vertex `u ≠ v` has a walk to `hub` avoiding `v`!
  have toHubAvoid : ∀ u : RoseVert, u ≠ v → ∃ w : roseGraph.Walk .hub u, v ∉ w.support := by
    intro u huv
    -- Helper walks along S3 cycle forwards (avoiding `k > k0`) and backwards (avoiding `k < k0`).
    have s3_fwd_avoid : ∀ (p : Fin 27) (k : ℕ) (hk : k < 1351),
        (∀ j (hj : j ≤ k), RoseVert.s3 p (.cyc ⟨j, by omega⟩) ≠ v) →
        ∃ w : roseGraph.Walk .hub (.s3 p (.cyc ⟨k, hk⟩)), v ∉ w.support := by
      intro p k
      induction k with
      | zero =>
        intro _ hno
        have hadj : roseGraph.Adj .hub (.s3 p (.cyc ⟨0, by decide⟩)) := Or.inl rfl
        refine ⟨Walk.cons hadj Walk.nil, ?_⟩
        intro hmem
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with h | h
        · exact hnhub h
        · exact (hno 0 le_rfl) h.symm
      | succ k ih =>
        intro hk hno
        obtain ⟨w, hw⟩ := ih (by omega) (fun j hj ↦ hno j (by omega))
        have hadj : roseGraph.Adj (.s3 p (.cyc ⟨k, by omega⟩))
            (.s3 p (.cyc ⟨k + 1, hk⟩)) := ⟨rfl, Or.inl rfl⟩
        refine ⟨w.concat hadj, ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro (h | h)
        · exact hw h
        · exact (hno (k + 1) le_rfl) h.symm
    have s3_bwd_avoid : ∀ (p : Fin 27) (m : ℕ) (hm : m < 1351),
        (∀ j (hj : j ≤ m), RoseVert.s3 p (.cyc ⟨1350 - j, by omega⟩) ≠ v) →
        ∃ w : roseGraph.Walk .hub (.s3 p (.cyc ⟨1350 - m, by omega⟩)), v ∉ w.support := by
      intro p m
      induction m with
      | zero =>
        intro _ hno
        have hadj : roseGraph.Adj .hub (.s3 p (.cyc ⟨1350 - 0, by decide⟩)) := Or.inr rfl
        refine ⟨Walk.cons hadj Walk.nil, ?_⟩
        intro hmem
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with h | h
        · exact hnhub h
        · exact (hno 0 le_rfl) h.symm
      | succ m ih =>
        intro hm hno
        obtain ⟨w, hw⟩ := ih (by omega) (fun j hj ↦ hno j (by omega))
        have hadj : roseGraph.Adj (.s3 p (.cyc ⟨1350 - m, by omega⟩))
            (.s3 p (.cyc ⟨1350 - (m + 1), by omega⟩)) := ⟨rfl, Or.inr (by dsimp; omega)⟩
        refine ⟨w.concat hadj, ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro (h | h)
        · exact hw h
        · exact (hno (m + 1) le_rfl) h.symm
    have s1_fwd_avoid : ∀ (p : Fin 91) (k : ℕ) (hk : k < 675),
        (∀ j (hj : j ≤ k), RoseVert.s1 p (.cyc ⟨j, by omega⟩) ≠ v) →
        ∃ w : roseGraph.Walk .hub (.s1 p (.cyc ⟨k, hk⟩)), v ∉ w.support := by
      intro p k
      induction k with
      | zero =>
        intro _ hno
        have hadj : roseGraph.Adj .hub (.s1 p (.cyc ⟨0, by decide⟩)) := Or.inl rfl
        refine ⟨Walk.cons hadj Walk.nil, ?_⟩
        intro hmem
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with h | h
        · exact hnhub h
        · exact (hno 0 le_rfl) h.symm
      | succ k ih =>
        intro hk hno
        obtain ⟨w, hw⟩ := ih (by omega) (fun j hj ↦ hno j (by omega))
        have hadj : roseGraph.Adj (.s1 p (.cyc ⟨k, by omega⟩))
            (.s1 p (.cyc ⟨k + 1, hk⟩)) := ⟨rfl, Or.inl rfl⟩
        refine ⟨w.concat hadj, ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro (h | h)
        · exact hw h
        · exact (hno (k + 1) le_rfl) h.symm
    have s1_bwd_avoid : ∀ (p : Fin 91) (m : ℕ) (hm : m < 675),
        (∀ j (hj : j ≤ m), RoseVert.s1 p (.cyc ⟨674 - j, by omega⟩) ≠ v) →
        ∃ w : roseGraph.Walk .hub (.s1 p (.cyc ⟨674 - m, by omega⟩)), v ∉ w.support := by
      intro p m
      induction m with
      | zero =>
        intro _ hno
        have hadj : roseGraph.Adj .hub (.s1 p (.cyc ⟨674 - 0, by decide⟩)) := Or.inr rfl
        refine ⟨Walk.cons hadj Walk.nil, ?_⟩
        intro hmem
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hmem
        rcases hmem with h | h
        · exact hnhub h
        · exact (hno 0 le_rfl) h.symm
      | succ m ih =>
        intro hm hno
        obtain ⟨w, hw⟩ := ih (by omega) (fun j hj ↦ hno j (by omega))
        have hadj : roseGraph.Adj (.s1 p (.cyc ⟨674 - m, by omega⟩))
            (.s1 p (.cyc ⟨674 - (m + 1), by omega⟩)) := ⟨rfl, Or.inr (by dsimp; omega)⟩
        refine ⟨w.concat hadj, ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro (h | h)
        · exact hw h
        · exact (hno (m + 1) le_rfl) h.symm
    have s3_cyc_avoid : ∀ (p : Fin 27) (k : Fin 1351), RoseVert.s3 p (.cyc k) ≠ v →
        ∃ w : roseGraph.Walk .hub (.s3 p (.cyc k)), v ∉ w.support := by
      intro p k hk
      cases hv_case : v with
      | hub => exact absurd hv_case hnhub
      | s1 _ _ =>
        rw [← hv_case]
        exact s3_fwd_avoid p k.val k.isLt (fun j _ h ↦ by rw [hv_case] at h; cases h)
      | s3 pv vv =>
        cases vv with
        | tail a d => exact absurd hv_case (hns3t pv a d)
        | cyc kv =>
          rw [← hv_case]
          by_cases hqp : p = pv
          · subst hqp
            have hkne : k.val ≠ kv.val := fun h ↦ hk (by rw [hv_case]; congr 2; exact Fin.ext h)
            by_cases hlt : k.val < kv.val
            · exact s3_fwd_avoid p k.val k.isLt (fun j hj h ↦ by
                rw [hv_case] at h
                have : j = kv.val := congrArg Fin.val (S3Local.cyc.inj (RoseVert.s3.inj h).2)
                omega)
            · have hklt := k.isLt
              have hb := s3_bwd_avoid p (1350 - k.val) (by omega) (fun j hj h ↦ by
                rw [hv_case] at h
                have : 1350 - j = kv.val :=
                  congrArg Fin.val (S3Local.cyc.inj (RoseVert.s3.inj h).2)
                omega)
              have heq : (⟨1350 - (1350 - k.val), by omega⟩ : Fin 1351) = k :=
                Fin.ext (by dsimp; omega)
              rwa [heq] at hb
          · exact s3_fwd_avoid p k.val k.isLt (fun j _ h ↦ by
              rw [hv_case] at h; exact hqp (RoseVert.s3.inj h).1)
    have s1_cyc_avoid : ∀ (p : Fin 91) (k : Fin 675), RoseVert.s1 p (.cyc k) ≠ v →
        ∃ w : roseGraph.Walk .hub (.s1 p (.cyc k)), v ∉ w.support := by
      intro p k hk
      cases hv_case : v with
      | hub => exact absurd hv_case hnhub
      | s3 _ _ =>
        rw [← hv_case]
        exact s1_fwd_avoid p k.val k.isLt (fun j _ h ↦ by rw [hv_case] at h; cases h)
      | s1 pv vv =>
        cases vv with
        | tail d => exact absurd hv_case (hns1t pv d)
        | cyc kv =>
          rw [← hv_case]
          by_cases hqp : p = pv
          · subst hqp
            have hkne : k.val ≠ kv.val := fun h ↦ hk (by rw [hv_case]; congr 2; exact Fin.ext h)
            by_cases hlt : k.val < kv.val
            · exact s1_fwd_avoid p k.val k.isLt (fun j hj h ↦ by
                rw [hv_case] at h
                have : j = kv.val := congrArg Fin.val (S1Local.cyc.inj (RoseVert.s1.inj h).2)
                omega)
            · have hklt := k.isLt
              have hb := s1_bwd_avoid p (674 - k.val) (by omega) (fun j hj h ↦ by
                rw [hv_case] at h
                have : 674 - j = kv.val :=
                  congrArg Fin.val (S1Local.cyc.inj (RoseVert.s1.inj h).2)
                omega)
              have heq : (⟨674 - (674 - k.val), by omega⟩ : Fin 675) = k :=
                Fin.ext (by dsimp; omega)
              rwa [heq] at hb
          · exact s1_fwd_avoid p k.val k.isLt (fun j _ h ↦ by
              rw [hv_case] at h; exact hqp (RoseVert.s1.inj h).1)
    cases u with
    | hub => exact ⟨Walk.nil, by simp [huv.symm]⟩
    | s3 p loc =>
      cases loc with
      | cyc k => exact s3_cyc_avoid p k huv
      | tail a d =>
        have ha : s3Attach a - 1 < 1351 := by fin_cases a <;> decide
        have haeq : s3Attach a - 1 + 1 = s3Attach a := by fin_cases a <;> decide
        have ha_ne : RoseVert.s3 p (.cyc ⟨s3Attach a - 1, ha⟩) ≠ v :=
          fun h ↦ hns3a p a h.symm
        obtain ⟨w0, hw0⟩ := s3_cyc_avoid p ⟨s3Attach a - 1, ha⟩ ha_ne
        have htail : ∀ (m : ℕ) (hm : m < 55),
            ∃ w : roseGraph.Walk .hub (.s3 p (.tail a ⟨m, hm⟩)), v ∉ w.support := by
          intro m
          induction m with
          | zero =>
            intro _
            have hadj : roseGraph.Adj (.s3 p (.cyc ⟨s3Attach a - 1, ha⟩))
                (.s3 p (.tail a ⟨0, by decide⟩)) := ⟨rfl, rfl, haeq⟩
            refine ⟨w0.concat hadj, ?_⟩
            rw [Walk.support_concat, List.mem_append, List.mem_singleton]
            rintro (h | h)
            · exact hw0 h
            · exact hns3t p a ⟨0, by decide⟩ h
          | succ m ihm =>
            intro hm
            obtain ⟨wm, hwm⟩ := ihm (by omega)
            have hadj : roseGraph.Adj (.s3 p (.tail a ⟨m, by omega⟩))
                (.s3 p (.tail a ⟨m + 1, hm⟩)) := ⟨rfl, rfl, Or.inl rfl⟩
            refine ⟨wm.concat hadj, ?_⟩
            rw [Walk.support_concat, List.mem_append, List.mem_singleton]
            rintro (h | h)
            · exact hwm h
            · exact hns3t p a ⟨m + 1, hm⟩ h
        exact htail d.val d.isLt
    | s1 p loc =>
      cases loc with
      | cyc k => exact s1_cyc_avoid p k huv
      | tail d =>
        have ha_ne : RoseVert.s1 p (.cyc ⟨337, by decide⟩) ≠ v := fun h ↦ hns1a p h.symm
        obtain ⟨w0, hw0⟩ := s1_cyc_avoid p ⟨337, by decide⟩ ha_ne
        have htail : ∀ (m : ℕ) (hm : m < 55),
            ∃ w : roseGraph.Walk .hub (.s1 p (.tail ⟨m, hm⟩)), v ∉ w.support := by
          intro m
          induction m with
          | zero =>
            intro _
            have hadj : roseGraph.Adj (.s1 p (.cyc ⟨337, by decide⟩))
                (.s1 p (.tail ⟨0, by decide⟩)) := ⟨rfl, rfl, rfl⟩
            refine ⟨w0.concat hadj, ?_⟩
            rw [Walk.support_concat, List.mem_append, List.mem_singleton]
            rintro (h | h)
            · exact hw0 h
            · exact hns1t p ⟨0, by decide⟩ h
          | succ m ihm =>
            intro hm
            obtain ⟨wm, hwm⟩ := ihm (by omega)
            have hadj : roseGraph.Adj (.s1 p (.tail ⟨m, by omega⟩))
                (.s1 p (.tail ⟨m + 1, hm⟩)) := ⟨rfl, Or.inl rfl⟩
            refine ⟨wm.concat hadj, ?_⟩
            rw [Walk.support_concat, List.mem_append, List.mem_singleton]
            rintro (h | h)
            · exact hwm h
            · exact hns1t p ⟨m + 1, hm⟩ h
        exact htail d.val d.isLt
  obtain ⟨wx, hwx⟩ := toHubAvoid x hxv
  obtain ⟨wy, hwy⟩ := toHubAvoid y hyv
  have hv_mem := hsep (wx.reverse.append wy)
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv_mem
  exact hv_mem.elim hwx hwy


end CounterexampleCactusStructure

end Papers.arxiv_2307_08505
