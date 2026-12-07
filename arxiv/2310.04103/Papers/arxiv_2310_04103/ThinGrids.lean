module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pakanun Dokyeesun, "Maker-Breaker
   domination game on Cartesian products of graphs", arXiv:2310.04103 (v3),
   https://arxiv.org/abs/2310.04103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04103.ThinGridLowerBounds
import Papers.arxiv_2310_04103.GridGraphs

/-!
# Exact Maker–Breaker Domination Numbers of Thin Grids $P_2 \mathbin{\square} P_n$

This module completes the proof of Forcan and Qi's exact Maker–Breaker domination number formulas
for thin grids $P_2 \mathbin{\square} P_n$ recalled in Section 2 of Pakanun Dokyeesun,
*Maker-Breaker domination game on Cartesian products of graphs* (`arXiv:2310.04103v3`), proved
under standard Lean axioms:
$$\gamma_{\mathrm{MB}}'(P_2 \mathbin{\square} P_n) = n \quad (n \ge 1), \qquad
  \gamma_{\mathrm{MB}}(P_2 \mathbin{\square} P_n) = n - 2 \quad (n \ge 13).$$

Combining the S-game product upper bound with `not_grid_stallerTurnDomWinsIn` yields
$\gamma_{\mathrm{MB}}'(P_2 \mathbin{\square} P_n) = n$ for all $n \ge 1$. For the D-game, we
construct an explicit $11$-move Dominator winning strategy on $P_2 \mathbin{\square} P_{13}$
(`dominatorWinsIn_eleven_p2p13`): Dominator opens at $(0, 6)$, reduces Staller's first move to
columns $6 \le c \le 12$ by horizontal reflection, plays a second move splitting the residual
closed-neighborhood hypergraph across either column $6$ ($3 + 6 = 9$ moves) or column $7$
($5 + 4 = 9$ moves) via `hStalTurnWins_combine`, and closes each finite sub-hypergraph by a
verified `UStrat` pairing-tree certificate. Column-splitting subadditivity
(`mbdNumber_boxProd_pathGraph_add_le`) together with `not_grid_dominatorWinsIn` then determines
$\gamma_{\mathrm{MB}}(P_2 \mathbin{\square} P_n) = n - 2$ for every $n \ge 13$.

## Main declarations

- `Papers.«arxiv-2310.04103».mbdSecondNumber_pathGraph_two_boxProd`
- `Papers.«arxiv-2310.04103».dominatorWinsIn_eleven_p2p13`
- `Papers.«arxiv-2310.04103».mbdNumber_pathGraph_two_boxProd`
- `Papers.«arxiv-2310.04103».mbd_pathGraph_two_boxProd`

## Source correspondence

- `main.tex`, Section 2:
  - Theorem 2.10 (`\label{thm:P2}`): `mbdSecondNumber_pathGraph_two_boxProd`,
    `dominatorWinsIn_eleven_p2p13`, `mbdNumber_pathGraph_two_boxProd`,
    `mbd_pathGraph_two_boxProd`.
-/

public section

namespace Papers.arxiv_2310_04103

/-! ### 1. Exact S-Game Formula on $P_2 \mathbin{\square} P_n$ -/

/-- Exact S-game Maker–Breaker domination number of thin grids (Forcan–Qi):
$\gamma_{\mathrm{MB}}'(P_2 \mathbin{\square} P_n) = n$ for every $n \ge 1$. -/
theorem mbdSecondNumber_pathGraph_two_boxProd {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n).mbdSecondNumber = n := by
  apply le_antisymm
  · calc (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n).mbdSecondNumber
        ≤ (Fintype.card (Fin n) : ℕ∞) * (SimpleGraph.pathGraph 2).mbdSecondNumber :=
          SimpleGraph.mbdSecondNumber_boxProd_le_left _ _
      _ = n := by simp [SimpleGraph.mbdSecondNumber_pathGraph_two]
  · rw [SimpleGraph.mbdSecondNumber_eq_iInf, le_iInf₂_iff]
    intro k hk
    by_contra hlt
    have hk_lt : k < n := ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt)
    exact not_grid_stallerTurnDomWinsIn hn
      (hk.mono_steps (by omega : k ≤ n - 1))

/-! ### 2. Sub-Grid Column Splitting on $P_2 \mathbin{\square} P_{13}$ -/

private def gridHorizRevIso (n : ℕ) : gridGraph n ≃g gridGraph n where
  toFun p := (p.1, Fin.revPerm p.2)
  invFun p := (p.1, Fin.revPerm p.2)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  map_rel_iff' := by
    rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
    simp only [Equiv.coe_fn_mk, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
      Fin.ext_iff, Fin.revPerm_apply, Fin.val_rev]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨by omega, h2⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨by omega, h2⟩

private def subNbhList (M r c : ℕ) : List ℕ :=
  [r * M + c, (1 - r) * M + c] ++
    (if 0 < c then [r * M + (c - 1)] else []) ++
    (if c + 1 < M then [r * M + (c + 1)] else [])

private def subGridEdges (M : ℕ) (omitLT omitRT : Bool) : List (List ℕ) :=
  (List.range M).flatMap fun c ↦
    ([0, 1] : List ℕ).filterMap fun r ↦
      if (omitLT && r == 0 && c == 0) || (omitRT && r == 0 && c + 1 == M) then none
      else some (subNbhList M r c)

private lemma subNbhList_mem_edgesFinSet {M r c : ℕ} {omitLT omitRT : Bool}
    (hr : r < 2) (hc : c < M)
    (hnLT : ¬(omitLT = true ∧ r = 0 ∧ c = 0))
    (hnRT : ¬(omitRT = true ∧ r = 0 ∧ c + 1 = M)) :
    listFinSet (2 * M) (subNbhList M r c) ∈
      edgesFinSet (2 * M) (subGridEdges M omitLT omitRT) := by
  refine ⟨subNbhList M r c, ?_, rfl⟩
  simp only [subGridEdges, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨c, hc, r, by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp, ?_⟩
  have hcond : ((omitLT && r == 0 && c == 0) ||
      (omitRT && r == 0 && c + 1 == M)) = false := by
    rw [Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · cases omitLT <;> simp_all
    · cases omitRT <;> simp_all
  simp [hcond]

private def fSub (M off : ℕ) (hM : 0 < M) (hoff : off + M ≤ 13)
    (u : Fin (2 * M)) : Fin 2 × Fin 13 :=
  (⟨u.val / M, (Nat.div_lt_iff_lt_mul hM).mpr (by have := u.isLt; omega)⟩,
   ⟨u.val % M + off, by have := Nat.mod_lt u.val hM; omega⟩)

private lemma div_mod_mul_add {M a b : ℕ} (hM : 0 < M) (hb : b < M) :
    (a * M + b) / M = a ∧ (a * M + b) % M = b :=
  ⟨by rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hb, Nat.add_zero],
   by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩

private lemma mul_add_lt_two_mul {r M b : ℕ} (hr : r < 2) (hb : b < M) : r * M + b < 2 * M := by
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> omega

private lemma fSub_injective {M off : ℕ} (hM : 0 < M) (hoff : off + M ≤ 13) :
    Function.Injective (fSub M off hM hoff) := by
  intro u₁ u₂ h
  simp only [fSub, Prod.mk.injEq, Fin.ext_iff] at h
  have hmod : u₁.val % M = u₂.val % M := by omega
  apply Fin.ext
  rw [← Nat.div_add_mod u₁.val M, ← Nat.div_add_mod u₂.val M, h.1, hmod]

private lemma fSub_mk {M off : ℕ} (hM : 0 < M) (hoff : off + M ≤ 13)
    (v : Fin 2 × Fin 13) (hlo : off ≤ v.2.val) (hhi : v.2.val < off + M) :
    fSub M off hM hoff ⟨v.1.val * M + (v.2.val - off),
      mul_add_lt_two_mul v.1.isLt (by omega)⟩ = v := by
  obtain ⟨hd, hm⟩ := div_mod_mul_add (a := v.1.val) hM (b := v.2.val - off) (by omega)
  ext
  · dsimp [fSub]; exact hd
  · dsimp [fSub]; omega

private lemma image_subNbhList_subset {M off r c : ℕ} (hM : 0 < M) (hoff : off + M ≤ 13)
    (hr : r < 2) (hc : c < M) :
    fSub M off hM hoff '' listFinSet (2 * M) (subNbhList M r c) ⊆
      (gridGraph 13).closedNeighborSet (gPt r (c + off) hr (by omega)) := by
  rintro _ ⟨u, hu, rfl⟩
  simp only [mem_listFinSet, subNbhList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hu
  rw [mem_gridClosedNbh]
  rcases hu with ((h1 | h2) | h3) | h4
  · obtain ⟨_, hm⟩ := div_mod_mul_add (a := r) hM hc
    exact Or.inl (by simp only [fSub, gPt_snd]; rw [h1, hm])
  · obtain ⟨_, hm⟩ := div_mod_mul_add (a := 1 - r) hM hc
    exact Or.inl (by simp only [fSub, gPt_snd]; rw [h2, hm])
  · split_ifs at h3 with hc0
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      obtain ⟨hd, hm⟩ := div_mod_mul_add (a := r) hM (b := c - 1) (by omega)
      exact Or.inr ⟨by simp only [fSub, gPt_fst]; rw [h3, hd],
        Or.inr (by simp only [fSub, gPt_snd]; rw [h3, hm]; omega)⟩
    · simp at h3
  · split_ifs at h4 with hc1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      obtain ⟨hd, hm⟩ := div_mod_mul_add (a := r) hM (b := c + 1) hc1
      exact Or.inr ⟨by simp only [fSub, gPt_fst]; rw [h4, hd],
        Or.inl (by simp only [fSub, gPt_snd]; rw [h4, hm]; omega)⟩
    · simp at h4

private lemma preimage_fSub_singleton_out {M off : ℕ} (hM : 0 < M) (hoff : off + M ≤ 13)
    (p : Fin 2 × Fin 13) (hout : p.2.val < off ∨ off + M ≤ p.2.val) :
    fSub M off hM hoff ⁻¹' ({p} : Set (Fin 2 × Fin 13)) = ∅ := by
  ext u
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  intro heq
  have hc := congrArg (fun x : Fin 2 × Fin 13 ↦ x.2.val) heq
  dsimp [fSub] at hc
  have := Nat.mod_lt u.val hM
  omega

private lemma preimage_fSub_singleton_in {M off : ℕ} (hM : 0 < M) (hoff : off + M ≤ 13)
    (p : Fin 2 × Fin 13) (hlo : off ≤ p.2.val) (hhi : p.2.val < off + M) :
    fSub M off hM hoff ⁻¹' ({p} : Set (Fin 2 × Fin 13)) =
      listFinSet (2 * M) [p.1.val * M + (p.2.val - off)] := by
  let idx : Fin (2 * M) :=
    ⟨p.1.val * M + (p.2.val - off), mul_add_lt_two_mul p.1.isLt (by omega)⟩
  have hmk : fSub M off hM hoff idx = p := fSub_mk hM hoff p hlo hhi
  have hiff : ∀ u, fSub M off hM hoff u = p ↔ u = idx := fun u ↦ by
    rw [← hmk]; exact (fSub_injective hM hoff).eq_iff
  ext u
  simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff, mem_listFinSet,
    List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
  rfl

private lemma grid13_col_split {cut k₁ k₂ : ℕ} {omitRT₁ omitLT₂ : Bool}
    (hcut1 : 0 < cut) (hcut2 : cut < 13)
    {XL₁ YL₁ XL₂ YL₂ : List ℕ} {st₁ st₂ : UStrat}
    {X Y : Set (Fin 2 × Fin 13)} (hXY : Disjoint X Y)
    (hX₁ : fSub cut 0 hcut1 (by omega) ⁻¹' X = listFinSet (2 * cut) XL₁)
    (hY₁ : fSub cut 0 hcut1 (by omega) ⁻¹' Y = listFinSet (2 * cut) YL₁)
    (hX₂ : fSub (13 - cut) cut (by omega) (by omega) ⁻¹' X =
      listFinSet (2 * (13 - cut)) XL₂)
    (hY₂ : fSub (13 - cut) cut (by omega) (by omega) ⁻¹' Y =
      listFinSet (2 * (13 - cut)) YL₂)
    (homit₁ : omitRT₁ = true → gPt 0 cut (by omega) hcut2 ∈ X)
    (homit₂ : omitLT₂ = true → gPt 0 (cut - 1) (by omega) (by omega) ∈ X)
    (hchk₁ : checkUStrat (2 * cut) (subGridEdges cut false omitRT₁)
      st₁ false k₁ XL₁ YL₁ = true)
    (hchk₂ : checkUStrat (2 * (13 - cut)) (subGridEdges (13 - cut) omitLT₂ false)
      st₂ false k₂ XL₂ YL₂ = true) :
    (gridGraph 13).StallerTurnDomWinsIn (k₁ + k₂) X Y := by
  let f₁ := fSub cut 0 hcut1 (by omega)
  let f₂ := fSub (13 - cut) cut (by omega) (by omega)
  have hf₁ : Function.Injective f₁ := fSub_injective hcut1 (by omega)
  have hf₂ : Function.Injective f₂ := fSub_injective (by omega) (by omega)
  have hDisj : Disjoint (Set.range f₁) (Set.range f₂) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨u₁, rfl⟩ ⟨u₂, heq⟩
    have hc := congrArg (fun x : Fin 2 × Fin 13 ↦ x.2.val) heq
    dsimp [f₁, f₂, fSub] at hc
    have := Nat.mod_lt u₁.val hcut1
    omega
  have hXY₁ : Disjoint (listFinSet (2 * cut) XL₁) (listFinSet (2 * cut) YL₁) := by
    rw [← hX₁, ← hY₁]
    exact Set.disjoint_left.mpr fun u huX huY ↦ hXY.le_bot ⟨huX, huY⟩
  have hXY₂ : Disjoint (listFinSet (2 * (13 - cut)) XL₂)
      (listFinSet (2 * (13 - cut)) YL₂) := by
    rw [← hX₂, ← hY₂]
    exact Set.disjoint_left.mpr fun u huX huY ↦ hXY.le_bot ⟨huX, huY⟩
  have hW₁ := checkUStrat_sound st₁ false k₁ XL₁ YL₁ hXY₁ hchk₁
  have hW₂ := checkUStrat_sound st₂ false k₂ XL₂ YL₂ hXY₂ hchk₂
  refine (graph_hStalTurnWins_iff (gridGraph 13) (k₁ + k₂) X Y).mp ?_
  refine hStalTurnWins_combine f₁ f₂ hf₁ hf₂ hDisj (k₁ + k₂) rfl hXY₁ hXY₂ hXY
    (fun v hv ↦ ?_)
    (fun u₁ hu₁ hm ↦ hu₁ (by rw [← hX₁, ← hY₁]; exact hm))
    (fun u₂ hu₂ hm ↦ hu₂ (by rw [← hX₂, ← hY₂]; exact hm))
    (fun e he hdE ↦ ?_) hW₁ hW₂
  · by_cases hlt : v.2.val < cut
    · let u₁ : Fin (2 * cut) :=
        ⟨v.1.val * cut + (v.2.val - 0), mul_add_lt_two_mul v.1.isLt (by omega)⟩
      have hu₁ : f₁ u₁ = v := fSub_mk hcut1 (by omega) v (by omega) (by omega)
      refine Or.inl ⟨u₁, fun hm ↦ hv ?_, hu₁⟩
      rw [← hX₁, ← hY₁] at hm
      exact hm.imp (fun hx ↦ hu₁ ▸ hx) (fun hy ↦ hu₁ ▸ hy)
    · let u₂ : Fin (2 * (13 - cut)) :=
        ⟨v.1.val * (13 - cut) + (v.2.val - cut),
          mul_add_lt_two_mul v.1.isLt (by have := v.2.isLt; omega)⟩
      have hu₂ : f₂ u₂ = v :=
        fSub_mk (by omega) (by omega) v (by omega) (by have := v.2.isLt; omega)
      refine Or.inr ⟨u₂, fun hm ↦ hv ?_, hu₂⟩
      rw [← hX₂, ← hY₂] at hm
      exact hm.imp (fun hx ↦ hu₂ ▸ hx) (fun hy ↦ hu₂ ▸ hy)
  · rcases he with ⟨v, rfl⟩
    by_cases hlt : v.2.val < cut
    · have hnRT : ¬(omitRT₁ = true ∧ v.1.val = 0 ∧ v.2.val + 1 = cut) := by
        rintro ⟨ho, hr0, hc1⟩
        have hxN : gPt 0 cut (by omega) hcut2 ∈ (gridGraph 13).closedNeighborSet v := by
          rw [mem_gridClosedNbh]
          exact Or.inr ⟨by simp [hr0], Or.inl (by simp; omega)⟩
        exact Set.disjoint_left.mp hdE hxN (homit₁ ho)
      have he₁ := subNbhList_mem_edgesFinSet (omitLT := false) v.1.isLt hlt (by simp) hnRT
      have hv_eq : gPt v.1.val (v.2.val + 0) v.1.isLt (by omega) = v := by
        ext <;> simp
      have hsub₁ : f₁ '' listFinSet (2 * cut) (subNbhList cut v.1.val v.2.val) ⊆
          (gridGraph 13).closedNeighborSet v := by
        simpa only [hv_eq] using
          image_subNbhList_subset (off := 0) hcut1 (by omega) v.1.isLt hlt
      refine Or.inl ⟨_, he₁, Set.disjoint_left.mpr fun u₁ hu₁E hu₁X ↦ ?_, ?_⟩
      · rw [← hX₁] at hu₁X
        exact Set.disjoint_left.mp hdE (hsub₁ ⟨u₁, hu₁E, rfl⟩) hu₁X
      · rintro _ ⟨u₁, ⟨hu₁E, hu₁Y⟩, rfl⟩
        exact ⟨hsub₁ ⟨u₁, hu₁E, rfl⟩, fun hy ↦ hu₁Y (hY₁ ▸ hy)⟩
    · have hnLT : ¬(omitLT₂ = true ∧ v.1.val = 0 ∧ v.2.val - cut = 0) := by
        rintro ⟨ho, hr0, hc0⟩
        have hxN : gPt 0 (cut - 1) (by omega) (by omega) ∈
            (gridGraph 13).closedNeighborSet v := by
          rw [mem_gridClosedNbh]
          exact Or.inr ⟨by simp [hr0], Or.inr (by simp; omega)⟩
        exact Set.disjoint_left.mp hdE hxN (homit₂ ho)
      have he₂ := subNbhList_mem_edgesFinSet (M := 13 - cut) (r := v.1.val) (c := v.2.val - cut)
        (omitLT := omitLT₂) (omitRT := false) v.1.isLt (by have := v.2.isLt; omega) hnLT (by simp)
      have hv_eq : gPt v.1.val ((v.2.val - cut) + cut) v.1.isLt
          (by have := v.2.isLt; omega) = v := by
        ext
        · simp
        · simp only [gPt_snd]; omega
      have hsub₂ : f₂ '' listFinSet (2 * (13 - cut))
          (subNbhList (13 - cut) v.1.val (v.2.val - cut)) ⊆
          (gridGraph 13).closedNeighborSet v := by
        simpa only [hv_eq] using image_subNbhList_subset (M := 13 - cut) (off := cut)
          (r := v.1.val) (c := v.2.val - cut) (by omega) (by omega) v.1.isLt
          (by have := v.2.isLt; omega)
      refine Or.inr ⟨_, he₂, Set.disjoint_left.mpr fun u₂ hu₂E hu₂X ↦ ?_, ?_⟩
      · rw [← hX₂] at hu₂X
        exact Set.disjoint_left.mp hdE (hsub₂ ⟨u₂, hu₂E, rfl⟩) hu₂X
      · rintro _ ⟨u₂, ⟨hu₂E, hu₂Y⟩, rfl⟩
        exact ⟨hsub₂ ⟨u₂, hu₂E, rfl⟩, fun hy ↦ hu₂Y (hY₂ ▸ hy)⟩

private lemma not_isStallerWinningSet_singleton_grid13 (s : Fin 2 × Fin 13) :
    ¬ (gridGraph 13).IsStallerWinningSet {s} := by
  rw [SimpleGraph.isStallerWinningSet_iff]
  rintro ⟨v, hsub⟩
  have h0 : ((0 : Fin 2), v.2) ∈ (gridGraph 13).closedNeighborSet v := by
    rw [mem_gridClosedNbh]; exact Or.inl rfl
  have h1 : ((1 : Fin 2), v.2) ∈ (gridGraph 13).closedNeighborSet v := by
    rw [mem_gridClosedNbh]; exact Or.inl rfl
  have heq0 : ((0 : Fin 2), v.2) = s := Set.mem_singleton_iff.mp (hsub h0)
  have heq1 : ((1 : Fin 2), v.2) = s := Set.mem_singleton_iff.mp (hsub h1)
  have h01 := congrArg (fun x : Fin 2 × Fin 13 ↦ x.1.val) (heq0.trans heq1.symm)
  simp at h01

private lemma domStep13 {s₁ d₂ : Fin 2 × Fin 13}
    (hne1 : d₂ ≠ gPt 0 6) (hne2 : d₂ ≠ s₁)
    (hst : (gridGraph 13).StallerTurnDomWinsIn 9 ({d₂} ∪ {gPt 0 6}) {s₁}) :
    (gridGraph 13).DominatorWinsIn 10 {gPt 0 6} {s₁} := by
  rw [SimpleGraph.dominatorWinsIn_succ]
  refine Or.inr ⟨not_isStallerWinningSet_singleton_grid13 s₁, d₂, ?_, ?_⟩
  · rintro (rfl | rfl)
    · exact hne1 rfl
    · exact hne2 rfl
  · simpa only [Set.singleton_union] using hst

/-! ### 3. Precomputed `UStrat` Strategy Certificates for $P_2 \mathbin{\square} P_{13}$ -/

private def uStratLeft6 : UStrat :=
  .wait [(0, .dMove 1 (.pair [(6, 7), (2, 9)])), (1, .dMove 0 (.pair [(7, 8),
    (2, 3)])), (2, .dMove 1 (.wait [(0, .dMove 7 (.pair [(3, 4)])), (3, .dMove 7 (.pair [(4,
    9)])), (4, .dMove 7 (.pair [(3, 9)])), (5, .dMove 7 (.pair [(3, 4)])), (6,
    .dMove 7 (.pair [(3, 4)])), (7, .dMove 9 (.pair [(0, 6)])), (8, .dMove 7 (.pair [(3,
    4)])), (9, .dMove 7 (.pair [(3, 4)])), (11, .dMove 7 (.pair [(3, 4)]))])),
    (3, .dMove 0 (.pair [(1, 8), (2, 9)])), (4, .dMove 0 (.pair [(2, 3), (7, 8)])),
    (5, .dMove 0 (.pair [(1, 8), (2, 9)])), (6, .dMove 0 (.pair [(1, 8), (2, 9)])),
    (7, .dMove 0 (.pair [(1, 8), (2, 9)])), (8, .dMove 1 (.pair [(0, 6), (2, 9)])),
    (9, .dMove 0 (.pair [(7, 8), (2, 3)])), (11, .dMove 0 (.pair [(1, 8), (2, 9)]))]

private def uStratLeft7 : UStrat :=
  .wait [(0, .dMove 1 (.pair [(7, 8), (9, 10), (3, 4), (11, 12)])), (1, .dMove 7 (.pair [(2,
    8), (3, 9), (4, 10), (5, 11)])), (2, .dMove 1 (.pair [(0, 7), (9, 10), (3,
    4), (11, 12)])), (3, .dMove 9 (.pair [(0, 1), (7, 8), (4, 10), (5, 11)])),
    (4, .dMove 3 (.pair [(0, 1), (7, 8), (2, 9), (11, 12)])), (5, .dMove 1 (.pair [(0,
    7), (3, 4), (9, 10), (11, 12)])), (7, .dMove 1 (.pair [(0, 8), (9, 10), (3,
    4), (11, 12)])), (8, .dMove 1 (.pair [(0, 7), (9, 10), (3, 4), (11, 12)])),
    (9, .dMove 3 (.pair [(0, 1), (7, 8), (2, 10), (11, 12)])), (10, .dMove 3 (.pair [(0,
    1), (7, 8), (2, 9), (11, 12)])), (11, .dMove 0 (.wait [(1, .dMove 3 (.pair [(8,
    9), (4, 10), (5, 12)])), (2, .dMove 3 (.pair [(8, 9), (4, 10), (5, 12)])),
    (3, .dMove 10 (.pair [(4, 5), (12, 13), (1, 9)])), (4, .dMove 3 (.pair [(10,
    12), (5, 13), (8, 9)])), (5, .dMove 3 (.pair [(12, 13), (4, 10), (8, 9)])),
    (7, .dMove 3 (.pair [(8, 9), (4, 10), (5, 12)])), (8, .dMove 9 (.pair [(3,
    4), (10, 12), (5, 13)])), (9, .dMove 3 (.wait [(1, .dMove 8 (.pair [(4, 10),
    (5, 12)])), (2, .dMove 8 (.pair [(4, 10), (5, 12)])), (4, .dMove 8 (.pair [(10,
    12), (5, 13)])), (5, .dMove 8 (.pair [(12, 13), (4, 10)])), (7, .dMove 8 (.pair [(4,
    10), (5, 12)])), (8, .dMove 10 (.pair [(1, 7), (5, 12)])), (10, .dMove 8 (.pair [(4,
    12), (5, 13)])), (12, .dMove 8 (.pair [(4, 10), (5, 13)])), (13, .dMove 8 (.pair [(5,
    12), (4, 10)]))])), (10, .dMove 3 (.pair [(4, 12), (5, 13), (8, 9)])), (12,
    .dMove 3 (.pair [(4, 10), (5, 13), (8, 9)])), (13, .dMove 3 (.pair [(5, 12),
    (4, 10), (8, 9)]))])), (12, .dMove 7 (.pair [(4, 10), (2, 8), (3, 9), (5, 11)])),
    (13, .dMove 1 (.pair [(0, 7), (11, 12), (9, 10), (3, 4)]))]

private def uStratRight7_0 : UStrat :=
  .pair [(1, 8), (2, 3), (9, 10), (4, 5), (11, 12), (6, 13)]

private def uStratRight7_1 : UStrat :=
  .pair [(7, 8), (2, 3), (9, 10), (4, 5), (11, 12), (6, 13)]

private def uStratRight7_2 : UStrat :=
  .pair [(1, 7), (2, 3), (9, 10), (4, 5), (11, 12), (6, 13)]

private def uStratRight7_3 : UStrat :=
  .wait [(1, .dMove 3 (.pair [(7, 8), (9, 10), (4, 11), (5, 6), (12, 13)])),
    (3, .dMove 10 (.pair [(1, 9), (4, 5), (6, 13), (11, 12)])), (4, .dMove 3 (.pair [(8,
    9), (10, 11), (5, 6), (12, 13)])), (5, .dMove 4 (.pair [(6, 13), (11, 12),
    (1, 3), (9, 10), (7, 8)])), (6, .dMove 5 (.wait [(1, .dMove 3 (.pair [(12,
    13), (7, 8), (9, 10), (4, 11)])), (3, .dMove 9 (.pair [(4, 10), (12, 13)])),
    (4, .dMove 3 (.pair [(12, 13), (10, 11), (8, 9)])), (7, .dMove 1 (.pair [(12,
    13), (8, 9), (3, 4), (10, 11)])), (8, .dMove 3 (.pair [(9, 10), (1, 7), (12,
    13), (4, 11)])), (9, .dMove 3 (.pair [(8, 10), (1, 7), (12, 13), (4, 11)])),
    (10, .dMove 3 (.pair [(8, 9), (12, 13), (4, 11)])), (11, .dMove 3 (.pair [(12,
    13), (4, 10), (8, 9)])), (12, .dMove 13 (.wait [(1, .dMove 3 (.pair [(7, 8),
    (9, 10), (4, 11)])), (3, .dMove 9 (.pair [(4, 10)])), (4, .dMove 3 (.pair [(10,
    11), (8, 9)])), (7, .dMove 1 (.pair [(8, 9), (3, 4), (10, 11)])), (8, .dMove 3 (.pair [(9,
    10), (1, 7), (4, 11)])), (9, .dMove 3 (.pair [(8, 10), (1, 7), (4, 11)])),
    (10, .dMove 3 (.pair [(8, 9), (4, 11)])), (11, .dMove 3 (.pair [(4, 10), (8,
    9)]))])), (13, .dMove 12 (.wait [(1, .dMove 3 (.pair [(7, 8), (9, 10)])), (3,
    .dMove 9 (.pair [(4, 10)])), (4, .dMove 1 (.pair [(3, 10), (8, 9)])), (7, .dMove 1 (.pair [(8,
    9), (3, 4), (10, 11)])), (8, .dMove 1 (.pair [(9, 10), (3, 4)])), (9, .dMove 3 (.pair [(8,
    10), (1, 7)])), (10, .dMove 3 (.pair [(8, 9)])), (11, .dMove 1 (.pair [(8,
    9), (3, 10)]))]))])), (7, .dMove 1 (.pair [(8, 9), (3, 4), (10, 11), (5, 6),
    (12, 13)])), (8, .dMove 3 (.pair [(9, 10), (1, 7), (4, 11), (5, 6), (12, 13)])),
    (9, .dMove 3 (.pair [(8, 10), (1, 7), (4, 11), (5, 6), (12, 13)])), (10, .dMove 3 (.pair [(8,
    9), (4, 11), (5, 6), (12, 13)])), (11, .dMove 3 (.pair [(8, 9), (4, 10), (5,
    6), (12, 13)])), (12, .dMove 4 (.pair [(6, 13), (5, 11), (1, 3), (9, 10), (7,
    8)])), (13, .dMove 5 (.wait [(1, .dMove 3 (.pair [(6, 12), (7, 8), (9, 10),
    (4, 11)])), (3, .dMove 9 (.pair [(4, 10), (6, 12)])), (4, .dMove 3 (.pair [(6,
    12), (10, 11), (8, 9)])), (6, .dMove 12 (.wait [(1, .dMove 3 (.pair [(7, 8),
    (9, 10)])), (3, .dMove 9 (.pair [(4, 10)])), (4, .dMove 1 (.pair [(3, 10),
    (8, 9)])), (7, .dMove 1 (.pair [(8, 9), (3, 4), (10, 11)])), (8, .dMove 1 (.pair [(9,
    10), (3, 4)])), (9, .dMove 3 (.pair [(8, 10), (1, 7)])), (10, .dMove 3 (.pair [(8,
    9)])), (11, .dMove 1 (.pair [(8, 9), (3, 10)]))])), (7, .dMove 1 (.pair [(6,
    12), (8, 9), (3, 4), (10, 11)])), (8, .dMove 3 (.pair [(9, 10), (1, 7), (6,
    12), (4, 11)])), (9, .dMove 3 (.pair [(8, 10), (1, 7), (6, 12), (4, 11)])),
    (10, .dMove 3 (.pair [(8, 9), (6, 12), (4, 11)])), (11, .dMove 3 (.pair [(6,
    12), (4, 10), (8, 9)])), (12, .dMove 6 (.wait [(1, .dMove 3 (.pair [(7, 8),
    (9, 10), (4, 11)])), (3, .dMove 9 (.pair [(4, 10)])), (4, .dMove 3 (.pair [(10,
    11), (8, 9)])), (7, .dMove 1 (.pair [(8, 9), (3, 4), (10, 11)])), (8, .dMove 3 (.pair [(9,
    10), (1, 7), (4, 11)])), (9, .dMove 3 (.pair [(8, 10), (1, 7), (4, 11)])),
    (10, .dMove 3 (.pair [(8, 9), (4, 11)])), (11, .dMove 3 (.pair [(4, 10), (8,
    9)]))]))]))]

private def uStratRight7_4 : UStrat :=
  .wait [(1, .dMove 2 (.pair [(7, 8), (3, 10), (4, 5), (11, 12), (6, 13)])),
    (2, .dMove 3 (.pair [(8, 10), (1, 7), (4, 11), (5, 6), (12, 13)])), (3, .dMove 10 (.pair [(1,
    2), (7, 8), (4, 5), (6, 13), (11, 12)])), (4, .dMove 3 (.pair [(1, 7), (2,
    8), (10, 11), (5, 6), (12, 13)])), (5, .dMove 11 (.pair [(6, 13), (4, 12),
    (1, 7), (2, 3), (8, 10)])), (6, .dMove 5 (.wait [(1, .dMove 2 (.pair [(7, 8),
    (12, 13), (3, 10), (4, 11)])), (2, .dMove 3 (.pair [(8, 10), (1, 7), (12, 13),
    (4, 11)])), (3, .dMove 2 (.pair [(10, 11), (12, 13), (1, 7)])), (4, .dMove 2 (.pair [(12,
    13), (10, 11), (1, 7)])), (7, .dMove 1 (.pair [(12, 13), (2, 8), (3, 4), (10,
    11)])), (8, .dMove 2 (.pair [(1, 7), (12, 13), (3, 10), (4, 11)])), (10, .dMove 3 (.pair [(2,
    8), (1, 7), (12, 13), (4, 11)])), (11, .dMove 3 (.pair [(12, 13), (4, 10),
    (2, 8), (1, 7)])), (12, .dMove 13 (.wait [(1, .dMove 2 (.pair [(7, 8), (3,
    10), (4, 11)])), (2, .dMove 3 (.pair [(8, 10), (1, 7), (4, 11)])), (3, .dMove 2 (.pair [(10,
    11), (1, 7)])), (4, .dMove 2 (.pair [(10, 11), (1, 7)])), (7, .dMove 1 (.pair [(2,
    8), (3, 4), (10, 11)])), (8, .dMove 2 (.pair [(1, 7), (3, 10), (4, 11)])),
    (10, .dMove 3 (.pair [(2, 8), (1, 7), (4, 11)])), (11, .dMove 3 (.pair [(4,
    10), (2, 8), (1, 7)]))])), (13, .dMove 12 (.wait [(1, .dMove 2 (.pair [(7,
    8), (3, 10)])), (2, .dMove 3 (.pair [(8, 10), (1, 7)])), (3, .dMove 2 (.pair [(10,
    11), (1, 7)])), (4, .dMove 1 (.pair [(2, 8), (3, 10)])), (7, .dMove 1 (.pair [(2,
    8), (3, 4), (10, 11)])), (8, .dMove 1 (.pair [(2, 10), (3, 11)])), (10, .dMove 2 (.pair [(3,
    11), (1, 7)])), (11, .dMove 1 (.pair [(3, 10), (2, 8)]))]))])), (7, .dMove 1 (.pair [(2,
    8), (3, 4), (10, 11), (5, 6), (12, 13)])), (8, .dMove 2 (.pair [(1, 7), (3,
    10), (4, 5), (11, 12), (6, 13)])), (10, .dMove 3 (.pair [(2, 8), (1, 7), (4,
    11), (5, 6), (12, 13)])), (11, .dMove 3 (.pair [(1, 7), (2, 8), (4, 10), (5,
    6), (12, 13)])), (12, .dMove 11 (.pair [(6, 13), (4, 5), (1, 7), (2, 3), (8,
    10)])), (13, .dMove 5 (.wait [(1, .dMove 2 (.pair [(7, 8), (6, 12), (3, 10),
    (4, 11)])), (2, .dMove 3 (.pair [(8, 10), (1, 7), (6, 12), (4, 11)])), (3,
    .dMove 2 (.pair [(10, 11), (6, 12), (1, 7)])), (4, .dMove 2 (.pair [(6, 12),
    (10, 11), (1, 7)])), (6, .dMove 12 (.wait [(1, .dMove 2 (.pair [(7, 8), (3,
    10)])), (2, .dMove 3 (.pair [(8, 10), (1, 7)])), (3, .dMove 2 (.pair [(10,
    11), (1, 7)])), (4, .dMove 1 (.pair [(2, 8), (3, 10)])), (7, .dMove 1 (.pair [(2,
    8), (3, 4), (10, 11)])), (8, .dMove 1 (.pair [(2, 10), (3, 11)])), (10, .dMove 2 (.pair [(3,
    11), (1, 7)])), (11, .dMove 1 (.pair [(3, 10), (2, 8)]))])), (7, .dMove 1 (.pair [(6,
    12), (2, 8), (3, 4), (10, 11)])), (8, .dMove 2 (.pair [(1, 7), (6, 12), (3,
    10), (4, 11)])), (10, .dMove 3 (.pair [(2, 8), (1, 7), (6, 12), (4, 11)])),
    (11, .dMove 3 (.pair [(6, 12), (4, 10), (2, 8), (1, 7)])), (12, .dMove 6 (.wait [(1,
    .dMove 2 (.pair [(7, 8), (3, 10), (4, 11)])), (2, .dMove 3 (.pair [(8, 10),
    (1, 7), (4, 11)])), (3, .dMove 2 (.pair [(10, 11), (1, 7)])), (4, .dMove 2 (.pair [(10,
    11), (1, 7)])), (7, .dMove 1 (.pair [(2, 8), (3, 4), (10, 11)])), (8, .dMove 2 (.pair [(1,
    7), (3, 10), (4, 11)])), (10, .dMove 3 (.pair [(2, 8), (1, 7), (4, 11)])),
    (11, .dMove 3 (.pair [(4, 10), (2, 8), (1, 7)]))]))]))]

private def uStratRight6_0 : UStrat :=
  .wait [(1, .dMove 3 (.pair [(7, 8), (4, 5), (10, 11)])), (3, .dMove 9 (.pair [(1,
    8), (4, 5), (10, 11)])), (4, .dMove 3 (.pair [(5, 11), (9, 10), (7, 8)])),
    (5, .dMove 11 (.wait [(1, .dMove 3 (.pair [(6, 7), (8, 9)])), (3, .dMove 9 (.pair [(1,
    8), (4, 10)])), (4, .dMove 3 (.pair [(7, 8)])), (6, .dMove 1 (.pair [(8, 9),
    (3, 4)])), (7, .dMove 1 (.pair [(8, 9), (3, 4)])), (8, .dMove 3 (.pair [(7,
    9), (1, 6)])), (9, .dMove 3 (.pair [(7, 8)])), (10, .dMove 1 (.pair [(3, 4),
    (8, 9)]))])), (6, .dMove 3 (.pair [(7, 8), (4, 5), (10, 11)])), (7, .dMove 8 (.pair [(3,
    4), (5, 11), (9, 10)])), (8, .dMove 3 (.wait [(1, .dMove 7 (.pair [(4, 5),
    (10, 11)])), (4, .dMove 7 (.pair [(5, 11), (9, 10)])), (5, .dMove 11 (.pair [(7,
    9), (1, 6)])), (6, .dMove 7 (.pair [(4, 5), (10, 11)])), (7, .dMove 9 (.pair [(1,
    6), (5, 11)])), (9, .dMove 7 (.pair [(4, 10), (5, 11)])), (10, .dMove 7 (.pair [(5,
    11), (4, 9)])), (11, .dMove 5 (.wait [(1, .dMove 7 (.pair [(4, 9)])), (4, .dMove 7 (.pair [(9,
    10)])), (6, .dMove 7 (.pair [(4, 9)])), (7, .dMove 9 (.pair [(1, 6)])), (9,
    .dMove 7 (.pair [(4, 10)])), (10, .dMove 7 (.pair [(4, 9)]))]))])), (9, .dMove 3 (.pair [(7,
    8), (4, 10), (5, 11)])), (10, .dMove 3 (.pair [(5, 11), (4, 9), (7, 8)])),
    (11, .dMove 5 (.wait [(1, .dMove 3 (.pair [(7, 8), (4, 9)])), (3, .dMove 8 (.pair [(4,
    9)])), (4, .dMove 3 (.pair [(9, 10), (7, 8)])), (6, .dMove 3 (.pair [(7, 8),
    (4, 9)])), (7, .dMove 8 (.pair [(3, 4), (9, 10)])), (8, .dMove 9 (.pair [(1,
    3), (6, 7)])), (9, .dMove 3 (.pair [(7, 8), (4, 10)])), (10, .dMove 3 (.pair [(4,
    9), (7, 8)]))]))]

private def uStratRight6_1 : UStrat :=
  .wait [(0, .dMove 7 (.pair [(3, 9), (4, 5), (10, 11)])), (2, .dMove 7 (.pair [(3,
    4), (9, 10), (5, 11)])), (3, .dMove 9 (.pair [(0, 6), (4, 5), (10, 11)])),
    (4, .dMove 9 (.pair [(5, 11), (3, 10), (0, 6)])), (5, .dMove 10 (.pair [(4,
    11), (0, 6), (2, 9)])), (6, .dMove 7 (.pair [(3, 9), (4, 5), (10, 11)])), (7,
    .dMove 9 (.pair [(0, 6), (4, 5), (10, 11)])), (9, .dMove 10 (.wait [(0, .dMove 2 (.pair [(6,
    7), (4, 5)])), (2, .dMove 7 (.pair [(3, 4), (5, 11)])), (3, .dMove 2 (.pair [(0,
    6), (4, 5)])), (4, .dMove 2 (.pair [(5, 11), (0, 6)])), (5, .dMove 2 (.pair [(4,
    11), (0, 6)])), (6, .dMove 2 (.pair [(0, 7), (4, 5)])), (7, .dMove 2 (.pair [(0,
    6), (4, 5)])), (11, .dMove 2 (.pair [(4, 5), (0, 6)]))])), (10, .dMove 9 (.pair [(5,
    11), (3, 4), (0, 6)])), (11, .dMove 10 (.pair [(4, 5), (0, 6), (2, 9)]))]

private def uStratRight6_2 : UStrat :=
  .wait [(0, .dMove 4 (.pair [(6, 7), (8, 9), (5, 10)])), (2, .dMove 4 (.pair [(0,
    6), (8, 9), (5, 10)])), (4, .dMove 10 (.pair [(2, 9), (5, 11), (0, 6)])), (5,
    .dMove 4 (.pair [(10, 11), (8, 9), (0, 6)])), (6, .dMove 4 (.pair [(0, 7),
    (8, 9), (5, 10)])), (7, .dMove 4 (.pair [(0, 6), (8, 9), (5, 10)])), (8, .dMove 9 (.pair [(0,
    6), (4, 5), (10, 11)])), (9, .dMove 4 (.wait [(0, .dMove 7 (.pair [(8, 10),
    (5, 11)])), (2, .dMove 7 (.pair [(8, 10), (5, 11)])), (5, .dMove 8 (.pair [(10,
    11), (0, 6)])), (6, .dMove 7 (.pair [(8, 10), (5, 11)])), (7, .dMove 8 (.pair [(0,
    6), (5, 10)])), (8, .dMove 10 (.pair [(2, 7), (0, 6)])), (10, .dMove 8 (.pair [(5,
    11), (0, 6)])), (11, .dMove 8 (.pair [(5, 10), (0, 6)]))])), (10, .dMove 4 (.pair [(8,
    9), (5, 11), (0, 6)])), (11, .dMove 4 (.pair [(5, 10), (8, 9), (0, 6)]))]

private def uStratRight6_3 : UStrat :=
  .pair [(6, 7), (3, 8), (4, 5), (10, 11)]

private def uStratRight6_4 : UStrat :=
  .wait [(0, .dMove 3 (.pair [(6, 7), (5, 11), (9, 10)])), (1, .dMove 3 (.pair [(5,
    11), (9, 10), (6, 7)])), (3, .dMove 5 (.pair [(0, 6), (1, 7), (9, 10)])), (5,
    .dMove 11 (.pair [(3, 10), (0, 6), (1, 7)])), (6, .dMove 5 (.pair [(0, 7),
    (1, 8), (9, 10)])), (7, .dMove 5 (.pair [(0, 6), (1, 8), (9, 10)])), (8, .dMove 3 (.pair [(5,
    11), (9, 10), (6, 7)])), (9, .dMove 5 (.pair [(10, 11), (3, 8), (6, 7)])),
    (10, .dMove 5 (.pair [(9, 11), (3, 8), (6, 7)])), (11, .dMove 5 (.pair [(9,
    10), (0, 6), (1, 7)]))]

private def uStratRight6_5 : UStrat :=
  .wait [(0, .dMove 3 (.pair [(6, 7), (5, 11), (4, 9)])), (1, .dMove 3 (.pair [(5,
    11), (4, 9), (6, 7)])), (3, .dMove 4 (.pair [(8, 9), (5, 11), (6, 7)])), (4,
    .dMove 5 (.pair [(9, 11), (3, 8), (6, 7)])), (5, .dMove 11 (.pair [(3, 4),
    (8, 9), (6, 7)])), (6, .dMove 7 (.wait [(0, .dMove 3 (.pair [(5, 11), (4, 9)])),
    (1, .dMove 3 (.pair [(5, 11), (4, 9)])), (3, .dMove 4 (.pair [(8, 9), (5, 11)])),
    (4, .dMove 5 (.pair [(9, 11), (3, 8)])), (5, .dMove 11 (.pair [(3, 4), (8,
    9)])), (8, .dMove 3 (.pair [(5, 11), (4, 9)])), (9, .dMove 4 (.pair [(3, 8),
    (5, 11)])), (11, .dMove 5 (.pair [(4, 9), (3, 8)]))])), (7, .dMove 6 (.wait [(0,
    .dMove 3 (.pair [(5, 11), (4, 9)])), (1, .dMove 3 (.pair [(5, 11), (4, 9)])),
    (3, .dMove 4 (.pair [(8, 9), (5, 11)])), (4, .dMove 5 (.pair [(9, 11), (3,
    8)])), (5, .dMove 11 (.pair [(3, 4), (8, 9)])), (8, .dMove 3 (.pair [(5, 11),
    (4, 9)])), (9, .dMove 4 (.pair [(3, 8), (5, 11)])), (11, .dMove 5 (.pair [(4,
    9), (3, 8)]))])), (8, .dMove 3 (.pair [(5, 11), (4, 9), (6, 7)])), (9, .dMove 4 (.pair [(3,
    8), (5, 11), (6, 7)])), (11, .dMove 5 (.pair [(4, 9), (3, 8), (6, 7)]))]

private def uStratRight6_6 : UStrat :=
  .pair [(10, 11), (6, 7), (1, 2), (8, 9)]

private def uStratRight6_7 : UStrat :=
  .pair [(5, 10), (6, 7), (1, 2), (8, 9)]

private lemma check_uStratLeft6 :
    checkUStrat 12 (subGridEdges 6 false true) uStratLeft6 false 3 [10] [] = true := by decide

private lemma check_uStratLeft7 :
    checkUStrat 14 (subGridEdges 7 false false) uStratLeft7 false 5 [6] [] = true := by decide

/-! ### 4. 11-Move Strategy on $P_2 \mathbin{\square} P_{13}$ and General D-Game Formula -/

private lemma win_cut6 (rs cs : ℕ) (hrs : rs < 2) (hcs6 : 6 ≤ cs) (hcs13 : cs < 13)
    (hne06 : ¬(rs = 0 ∧ cs = 6)) (stR : UStrat)
    (hchkR : checkUStrat 14 (subGridEdges 7 false false) stR false 6 [0]
      [rs * 7 + (cs - 6)] = true) :
    (gridGraph 13).DominatorWinsIn 10 {gPt 0 6} {gPt rs cs hrs hcs13} := by
  let d₁ : Fin 2 × Fin 13 := gPt 0 6
  let s₁ : Fin 2 × Fin 13 := gPt rs cs hrs hcs13
  let d₂ : Fin 2 × Fin 13 := gPt 1 4
  have hs_ne06 : s₁ ≠ d₁ := fun h ↦ hne06 (by simpa [s₁, d₁] using h)
  have hd2_ne06 : d₂ ≠ d₁ := by simp [d₂, d₁]
  have hd2_nes1 : d₂ ≠ s₁ := fun h ↦ by
    have hc := congrArg (fun x : Fin 2 × Fin 13 ↦ x.2.val) h
    simp only [d₂, s₁, gPt_snd] at hc; omega
  refine domStep13 hd2_ne06 hd2_nes1 ?_
  have hXY : Disjoint (({d₂} : Set (Fin 2 × Fin 13)) ∪ {d₁}) ({s₁} : Set (Fin 2 × Fin 13)) := by
    refine Set.disjoint_singleton_right.mpr ?_
    rintro (h | h)
    · exact hd2_nes1 h.symm
    · exact hs_ne06 h
  have hX₁ : fSub 6 0 (by omega) (by omega) ⁻¹' (({d₂} : Set _) ∪ {d₁}) =
      listFinSet 12 [10] := by
    rw [Set.preimage_union,
      preimage_fSub_singleton_in (by omega) (by omega) d₂ (by simp [d₂]) (by simp [d₂]),
      preimage_fSub_singleton_out (by omega) (by omega) d₁ (Or.inr (by simp [d₁])),
      Set.union_empty]
    rfl
  have hY₁ : fSub 6 0 (by omega) (by omega) ⁻¹' ({s₁} : Set _) = listFinSet 12 [] := by
    rw [preimage_fSub_singleton_out (by omega) (by omega) s₁
      (Or.inr (by simp only [s₁, gPt_snd]; omega)), listFinSet_nil]
  have hX₂ : fSub 7 6 (by omega) (by omega) ⁻¹' (({d₂} : Set _) ∪ {d₁}) =
      listFinSet 14 [0] := by
    rw [Set.preimage_union,
      preimage_fSub_singleton_out (by omega) (by omega) d₂ (Or.inl (by simp [d₂])),
      preimage_fSub_singleton_in (by omega) (by omega) d₁ (by simp [d₁]) (by simp [d₁]),
      Set.empty_union]
    rfl
  have hY₂ : fSub 7 6 (by omega) (by omega) ⁻¹' ({s₁} : Set _) =
      listFinSet 14 [rs * 7 + (cs - 6)] := by
    simpa [s₁] using preimage_fSub_singleton_in (M := 7) (off := 6)
      (by omega) (by omega) s₁ (by simp only [s₁, gPt_snd]; omega)
      (by simp only [s₁, gPt_snd]; omega)
  exact grid13_col_split (cut := 6) (k₁ := 3) (k₂ := 6) (omitRT₁ := true) (omitLT₂ := false)
    (by omega) (by omega) hXY hX₁ hY₁ hX₂ hY₂
    (fun _ ↦ Or.inr rfl) (fun h ↦ Bool.noConfusion h) check_uStratLeft6 hchkR

private lemma win_cut7 (rs cs cd : ℕ) (hrs : rs < 2) (hcs9 : 9 ≤ cs) (hcs13 : cs < 13)
    (hcd7 : 7 ≤ cd) (hcd13 : cd < 13) (hne_sd : ¬(rs = 0 ∧ cs = cd)) (stR : UStrat)
    (hchkR : checkUStrat 12 (subGridEdges 6 true false) stR false 4 [cd - 7]
      [rs * 6 + (cs - 7)] = true) :
    (gridGraph 13).DominatorWinsIn 10 {gPt 0 6} {gPt rs cs hrs hcs13} := by
  let d₁ : Fin 2 × Fin 13 := gPt 0 6
  let s₁ : Fin 2 × Fin 13 := gPt rs cs hrs hcs13
  let d₂ : Fin 2 × Fin 13 := gPt 0 cd (by omega) hcd13
  have hs_ne06 : s₁ ≠ d₁ := fun h ↦ by
    have hc := congrArg (fun x : Fin 2 × Fin 13 ↦ x.2.val) h
    simp only [s₁, d₁, gPt_snd] at hc; omega
  have hd2_ne06 : d₂ ≠ d₁ := fun h ↦ by
    have hc := congrArg (fun x : Fin 2 × Fin 13 ↦ x.2.val) h
    simp only [d₂, d₁, gPt_snd] at hc; omega
  have hd2_nes1 : d₂ ≠ s₁ := fun h ↦ hne_sd (by
    obtain ⟨hr_eq, hc_eq⟩ := Prod.mk.inj h
    exact ⟨(congrArg Fin.val hr_eq).symm, (congrArg Fin.val hc_eq).symm⟩)
  refine domStep13 hd2_ne06 hd2_nes1 ?_
  have hXY : Disjoint (({d₂} : Set (Fin 2 × Fin 13)) ∪ {d₁}) ({s₁} : Set (Fin 2 × Fin 13)) := by
    refine Set.disjoint_singleton_right.mpr ?_
    rintro (h | h)
    · exact hd2_nes1 h.symm
    · exact hs_ne06 h
  have hX₁ : fSub 7 0 (by omega) (by omega) ⁻¹' (({d₂} : Set _) ∪ {d₁}) =
      listFinSet 14 [6] := by
    rw [Set.preimage_union,
      preimage_fSub_singleton_out (by omega) (by omega) d₂
        (Or.inr (by simp only [d₂, gPt_snd]; omega)),
      preimage_fSub_singleton_in (by omega) (by omega) d₁ (by simp [d₁]) (by simp [d₁]),
      Set.empty_union]
    rfl
  have hY₁ : fSub 7 0 (by omega) (by omega) ⁻¹' ({s₁} : Set _) = listFinSet 14 [] := by
    rw [preimage_fSub_singleton_out (by omega) (by omega) s₁
      (Or.inr (by simp only [s₁, gPt_snd]; omega)), listFinSet_nil]
  have hX₂ : fSub 6 7 (by omega) (by omega) ⁻¹' (({d₂} : Set _) ∪ {d₁}) =
      listFinSet 12 [cd - 7] := by
    rw [Set.preimage_union,
      preimage_fSub_singleton_in (by omega) (by omega) d₂
        (by simp only [d₂, gPt_snd]; omega) (by simp only [d₂, gPt_snd]; omega),
      preimage_fSub_singleton_out (by omega) (by omega) d₁ (Or.inl (by simp [d₁])),
      Set.union_empty]
    simp [d₂]
  have hY₂ : fSub 6 7 (by omega) (by omega) ⁻¹' ({s₁} : Set _) =
      listFinSet 12 [rs * 6 + (cs - 7)] := by
    simpa [s₁] using preimage_fSub_singleton_in (M := 6) (off := 7)
      (by omega) (by omega) s₁ (by simp only [s₁, gPt_snd]; omega)
      (by simp only [s₁, gPt_snd]; omega)
  exact grid13_col_split (cut := 7) (k₁ := 5) (k₂ := 4) (omitRT₁ := false) (omitLT₂ := true)
    (by omega) (by omega) hXY hX₁ hY₁ hX₂ hY₂
    (fun h ↦ Bool.noConfusion h) (fun _ ↦ Or.inr rfl) check_uStratLeft7 hchkR

private lemma domWinsIn_ten_p2p13_of_ge_six (s₁ : Fin 2 × Fin 13)
    (hne : s₁ ≠ gPt 0 6) (hge : 6 ≤ s₁.2.val) :
    (gridGraph 13).DominatorWinsIn 10 {gPt 0 6} {s₁} := by
  rcases s₁ with ⟨⟨rs, hrs⟩, ⟨cs, hcs⟩⟩
  dsimp at hge
  have hne' : ¬(rs = 0 ∧ cs = 6) := fun ⟨hr0, hc6⟩ ↦ hne (by ext <;> simp [hr0, hc6])
  change (gridGraph 13).DominatorWinsIn 10 {gPt 0 6} {gPt rs cs hrs hcs}
  rcases (by omega : cs = 6 ∨ cs = 7 ∨ cs = 8 ∨ cs = 9 ∨ cs = 10 ∨ cs = 11 ∨ cs = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hrs1 : rs = 1 := by omega
    subst hrs1
    exact win_cut6 1 6 hrs (by omega) hcs (by omega) uStratRight7_0 (by decide)
  · rcases (by omega : rs = 0 ∨ rs = 1) with rfl | rfl
    · exact win_cut6 0 7 hrs (by omega) hcs (by omega) uStratRight7_1 (by decide)
    · exact win_cut6 1 7 hrs (by omega) hcs (by omega) uStratRight7_2 (by decide)
  · rcases (by omega : rs = 0 ∨ rs = 1) with rfl | rfl
    · exact win_cut6 0 8 hrs (by omega) hcs (by omega) uStratRight7_3 (by decide)
    · exact win_cut6 1 8 hrs (by omega) hcs (by omega) uStratRight7_4 (by decide)
  · rcases (by omega : rs = 0 ∨ rs = 1) with rfl | rfl
    · exact win_cut7 0 9 7 hrs (by omega) hcs (by omega) (by omega) (by omega)
        uStratRight6_0 (by decide)
    · exact win_cut7 1 9 8 hrs (by omega) hcs (by omega) (by omega) (by omega)
        uStratRight6_1 (by decide)
  · rcases (by omega : rs = 0 ∨ rs = 1) with rfl | rfl
    · exact win_cut7 0 10 8 hrs (by omega) hcs (by omega) (by omega) (by omega)
        uStratRight6_2 (by decide)
    · exact win_cut7 1 10 9 hrs (by omega) hcs (by omega) (by omega) (by omega)
        uStratRight6_3 (by decide)
  · rcases (by omega : rs = 0 ∨ rs = 1) with rfl | rfl
    · exact win_cut7 0 11 9 hrs (by omega) hcs (by omega) (by omega) (by omega)
        uStratRight6_4 (by decide)
    · exact win_cut7 1 11 9 hrs (by omega) hcs (by omega) (by omega) (by omega)
        uStratRight6_5 (by decide)
  · rcases (by omega : rs = 0 ∨ rs = 1) with rfl | rfl
    · exact win_cut7 0 12 11 hrs (by omega) hcs (by omega) (by omega) (by omega)
        uStratRight6_6 (by decide)
    · exact win_cut7 1 12 11 hrs (by omega) hcs (by omega) (by omega) (by omega)
        uStratRight6_7 (by decide)

/-- Dominator wins the D-game on $P_2 \mathbin{\square} P_{13}$ within $11$ moves. -/
theorem dominatorWinsIn_eleven_p2p13 :
    (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 13).DominatorWinsIn 11 ∅ ∅ := by
  change (gridGraph 13).DominatorWinsIn (10 + 1) ∅ ∅
  rw [SimpleGraph.dominatorWinsIn_succ]
  refine Or.inr ⟨SimpleGraph.not_isStallerWinningSet_empty _, gPt 0 6, by simp, ?_⟩
  have hsing : insert (gPt 0 6) (∅ : Set (Fin 2 × Fin 13)) = {gPt 0 6} := by ext; simp
  rw [hsing, SimpleGraph.stallerTurnDomWinsIn_iff]
  refine Or.inr ⟨SimpleGraph.not_isStallerWinningSet_empty _, ⟨gPt 1 6, by simp⟩,
    fun s₁ hs₁ ↦ ?_⟩
  have hs₁_ne : s₁ ≠ gPt 0 6 := fun h ↦ hs₁ (Or.inl h)
  have hs_sing : insert s₁ (∅ : Set (Fin 2 × Fin 13)) = {s₁} := by ext; simp
  rw [hs_sing]
  by_cases hge : 6 ≤ s₁.2.val
  · exact domWinsIn_ten_p2p13_of_ge_six s₁ hs₁_ne hge
  · let aut := gridHorizRevIso 13
    have hfix : aut (gPt 0 6) = gPt 0 6 := by
      ext <;> simp [aut, gridHorizRevIso]
    have haut_ne : aut s₁ ≠ gPt 0 6 := fun h ↦ hs₁_ne (aut.injective (h.trans hfix.symm))
    have haut_ge : 6 ≤ (aut s₁).2.val := by
      change 6 ≤ (Fin.revPerm s₁.2).val
      simp only [Fin.revPerm_apply, Fin.val_rev]
      omega
    have hw := domWinsIn_ten_p2p13_of_ge_six (aut s₁) haut_ne haut_ge
    have himg : (gridGraph 13).DominatorWinsIn 10 (aut '' {gPt 0 6}) (aut '' {s₁}) := by
      simpa only [Set.image_singleton, hfix] using hw
    exact (aut.dominatorWinsIn_image_iff 10 {gPt 0 6} {s₁}).mp himg

/-- Exact D-game Maker–Breaker domination number of thin grids (Forcan–Qi):
$\gamma_{\mathrm{MB}}(P_2 \mathbin{\square} P_n) = n - 2$ for every $n \ge 13$. -/
theorem mbdNumber_pathGraph_two_boxProd {n : ℕ} (hn : 13 ≤ n) :
    (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n).mbdNumber = ↑(n - 2) := by
  have hp13 : (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 13).mbdNumber ≤ 11 :=
    ((SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 13).mbdNumber_le_natCast_iff 11).mpr
      dominatorWinsIn_eleven_p2p13
  apply le_antisymm
  · by_cases hn13 : n = 13
    · subst hn13; exact hp13
    · have hadd : 13 + (n - 13) = n := by omega
      have hsplit := mbdNumber_boxProd_pathGraph_add_le (SimpleGraph.pathGraph 2) 13 (n - 13)
      rw [hadd] at hsplit
      calc (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n).mbdNumber
          ≤ (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 13).mbdNumber +
              (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph (n - 13)).mbdSecondNumber :=
            hsplit.trans (min_le_right _ _)
        _ ≤ (11 : ℕ∞) + ↑(n - 13) := by
            rw [mbdSecondNumber_pathGraph_two_boxProd (by omega : 1 ≤ n - 13)]
            exact add_le_add hp13 le_rfl
        _ = ↑(n - 2) := by
            have h11 : (11 : ℕ∞) = ((11 : ℕ) : ℕ∞) := rfl
            rw [h11, ← Nat.cast_add]
            exact congrArg Nat.cast (by omega : 11 + (n - 13) = n - 2)
  · rw [SimpleGraph.mbdNumber_eq_iInf, le_iInf₂_iff]
    intro k hk
    by_contra hlt
    have hk_lt : k < n - 2 := ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt)
    exact not_grid_dominatorWinsIn (by omega : 3 ≤ n)
      (hk.mono_steps (by omega : k ≤ n - 3))

/-- Exact Maker–Breaker domination numbers of thin grids $P_2 \mathbin{\square} P_n$ (Forcan–Qi):
$\gamma_{\mathrm{MB}}'(P_2 \mathbin{\square} P_n) = n$ for all $n \ge 1$, and
$\gamma_{\mathrm{MB}}(P_2 \mathbin{\square} P_n) = n - 2$ for all $n \ge 13$. -/
theorem mbd_pathGraph_two_boxProd :
    (∀ {n : ℕ}, 1 ≤ n →
      (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n).mbdSecondNumber = n) ∧
    (∀ {n : ℕ}, 13 ≤ n →
      (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph n).mbdNumber = ↑(n - 2)) :=
  ⟨fun hn ↦ mbdSecondNumber_pathGraph_two_boxProd hn,
   fun hn ↦ mbdNumber_pathGraph_two_boxProd hn⟩

end Papers.arxiv_2310_04103
