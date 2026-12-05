module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liran Ron-George, Ariel Yadin, "Groups with
   finitely many Busemann points", arXiv:2305.02303 (v1), https://arxiv.org/abs/2305.02303.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02303.GraphHoroboundary

/-!
# Grove Graphs of Arbitrary Growth with Singleton Horoboundary

Formalization of Example 4.2 (`\label{exm:general graph exp growth}`, Figure `\label{fig:grove}`)
from Liran Ron-George and Ariel Yadin, *Groups with finitely many Busemann points*
(`arXiv:2305.02303v1`, `finite_Buseman_boundary-arxiv.tex`).

Attaching arbitrary finite connected graphs `(G n, x n)` along the one-sided path spine `ℕ` yields
a connected locally-ball-finite graph `groveGraph G x` whose horoboundary, Busemann boundary, and
set of Busemann points at `Sum.inl 0` all collapse to the singleton `{groveHorofunction G x}`,
while its metric balls can grow faster than any prescribed function `f : ℕ → ℕ`.

All declarations live strictly in `namespace Papers.«arxiv-2305.02303»`.
-/

public section

namespace Papers.arxiv_2305_02303

open Filter Function Set
open scoped Topology

private lemma walk_split_at_spine_src {W : ℕ → Type*} {G : ∀ n, SimpleGraph (W n)}
    {x : ∀ n, W n} :
    ∀ {u v : GroveVert W} {m : ℕ}, groveIndex u = m → groveIndex v ≠ m →
      ∀ p : (groveGraph G x).Walk u v,
        ∃ (p₁ : (groveGraph G x).Walk u (.inl m)) (p₂ : (groveGraph G x).Walk (.inl m) v),
          p.length = p₁.length + p₂.length
  | _, _, _, hum, hne, .nil => absurd hum hne
  | u, v, m, hum, hne, .cons (v := w) hadj q => by
    by_cases hwm : groveIndex w = m
    · obtain ⟨q₁, q₂, hlen⟩ := walk_split_at_spine_src hwm hne q
      refine ⟨.cons hadj q₁, q₂, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, hlen]; omega
    · have hu_eq : u = .inl m := by
        have hadj' : GroveAdj G x u w := (groveGraph_adj G x u w).mp hadj
        cases hadj' with
        | spine_succ _ => rw [groveIndex_inl] at hum; subst hum; rfl
        | spine_pred _ => rw [groveIndex_inl] at hum; subst hum; rfl
        | leaf _ => rw [groveIndex_inr] at hum hwm; exact absurd hum hwm
        | bridge_out _ => rw [groveIndex_inl] at hum; subst hum; rfl
        | bridge_in _ =>
          rw [groveIndex_inr] at hum
          rw [groveIndex_inl] at hwm
          exact absurd hum hwm
      subst hu_eq
      exact ⟨.nil, .cons hadj q, by simp⟩

private lemma walk_length_ge_index_diff {W : ℕ → Type*} {G : ∀ n, SimpleGraph (W n)}
    {x : ∀ n, W n} :
    ∀ {u v : GroveVert W} (p : (groveGraph G x).Walk u v),
      Int.natAbs ((groveIndex u : ℤ) - (groveIndex v : ℤ)) ≤ p.length
  | _, _, .nil => by simp
  | u, v, .cons (v := w) hadj q => by
    have hstep : Int.natAbs ((groveIndex u : ℤ) - (groveIndex w : ℤ)) ≤ 1 := by
      have hadj' : GroveAdj G x u w := (groveGraph_adj G x u w).mp hadj
      cases hadj' <;> simp [groveIndex_inl, groveIndex_inr]
    have hq := walk_length_ge_index_diff q
    have htri := Int.natAbs_add_le ((groveIndex u : ℤ) - (groveIndex w : ℤ))
      ((groveIndex w : ℤ) - (groveIndex v : ℤ))
    simp only [SimpleGraph.Walk.length_cons]; omega

private lemma spine_walk {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n) (n : ℕ) :
    ∀ d : ℕ, ∃ p : (groveGraph G x).Walk (.inl n) (.inl (n + d)), p.length = d
  | 0 => ⟨.nil, rfl⟩
  | d + 1 => by
    obtain ⟨p, hp⟩ := spine_walk G x n d
    have hadj : (groveGraph G x).Adj (.inl (n + d)) (.inl (n + d + 1)) :=
      (groveGraph_adj G x _ _).mpr (GroveAdj.spine_succ (n + d))
    exact ⟨p.append (.cons hadj .nil), by simp [hp]⟩

private lemma spine_walk_from_zero {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n)
    (n : ℕ) : ∃ p : (groveGraph G x).Walk (.inl 0) (.inl n), p.length = n := by
  have h := spine_walk G x 0 n
  rwa [Nat.zero_add] at h

private lemma leaf_reachable {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n)
    {n : ℕ} : ∀ {a b : W n}, (G n).Walk a b →
      (groveGraph G x).Reachable (.inr ⟨n, a⟩) (.inr ⟨n, b⟩)
  | _, _, .nil => SimpleGraph.Reachable.refl _
  | _, _, .cons hadj q =>
    (SimpleGraph.Adj.reachable ((groveGraph_adj G x _ _).mpr (GroveAdj.leaf hadj))).trans
      (leaf_reachable G x q)

/-- If every component graph `G n` is connected, then `groveGraph G x` is connected. -/
theorem connected_groveGraph {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n)
    (hG : ∀ n, (G n).Connected) : (groveGraph G x).Connected := by
  have hspine : ∀ n : ℕ, (groveGraph G x).Reachable (.inl 0) (.inl n) := fun n ↦ by
    obtain ⟨p, -⟩ := spine_walk_from_zero G x n; exact ⟨p⟩
  have h0 : ∀ u : GroveVert W, (groveGraph G x).Reachable (.inl 0) u := fun u ↦ by
    cases u with
    | inl n => exact hspine n
    | inr p =>
      rcases p with ⟨n, y⟩
      obtain ⟨w⟩ := (hG n) (x n) y
      have hbr : (groveGraph G x).Reachable (.inl n) (.inr ⟨n, x n⟩) :=
        SimpleGraph.Adj.reachable ((groveGraph_adj G x _ _).mpr (GroveAdj.bridge_out n))
      exact ((hspine n).trans hbr).trans (leaf_reachable G x w)
  have : Nonempty (GroveVert W) := ⟨Sum.inl 0⟩
  exact SimpleGraph.Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- Distance along the spine `ℕ` inside `groveGraph G x` equals `|a - b|`. -/
theorem dist_groveGraph_spine {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n)
    (a b : ℕ) :
    (groveGraph G x).dist (.inl a) (.inl b) = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [SimpleGraph.dist_comm, this b a (le_of_not_ge hab)]; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨q, hq⟩ := spine_walk G x a d
  apply le_antisymm ((SimpleGraph.dist_le q).trans (by omega))
  obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist ⟨q⟩
  have hdiff := walk_length_ge_index_diff p
  simp only [groveIndex_inl] at hdiff
  omega

/-- Exact cut-vertex distance decomposition on `groveGraph G x`: whenever
`groveIndex z < groveIndex y`,
`d(y, z) = d(y, groveIndex y) + d(groveIndex y, groveIndex z) + d(groveIndex z, z)`. -/
theorem dist_groveGraph_of_lt {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n)
    (hG : ∀ n, (G n).Connected) {y z : GroveVert W} (hlt : groveIndex z < groveIndex y) :
    (groveGraph G x).dist y z =
      (groveGraph G x).dist y (.inl (groveIndex y)) +
        (groveGraph G x).dist (.inl (groveIndex y)) (.inl (groveIndex z)) +
        (groveGraph G x).dist (.inl (groveIndex z)) z := by
  have hconn := connected_groveGraph G x hG
  apply le_antisymm
  · have h1 := hconn.dist_triangle (u := y) (v := .inl (groveIndex y)) (w := z)
    have h2 := hconn.dist_triangle (u := .inl (groveIndex y)) (v := .inl (groveIndex z)) (w := z)
    omega
  · obtain ⟨p, hp⟩ := (hconn y z).exists_walk_length_eq_dist
    obtain ⟨p₁, q, hlen₁⟩ := walk_split_at_spine_src rfl hlt.ne p
    obtain ⟨r₁, r₂, hlen₂⟩ := walk_split_at_spine_src (m := groveIndex z) rfl
      (by simp only [groveIndex_inl]; exact hlt.ne') q.reverse
    have hd1 : (groveGraph G x).dist y (.inl (groveIndex y)) ≤ p₁.length := SimpleGraph.dist_le p₁
    have hd2 : (groveGraph G x).dist (.inl (groveIndex y)) (.inl (groveIndex z)) ≤ r₂.length := by
      rw [dist_groveGraph_spine]
      have hdiff := walk_length_ge_index_diff r₂
      simp only [groveIndex_inl] at hdiff; omega
    have hd3 : (groveGraph G x).dist (.inl (groveIndex z)) z ≤ r₁.length := by
      simpa only [SimpleGraph.Walk.length_reverse] using SimpleGraph.dist_le r₁.reverse
    have hq_len : q.length = r₁.length + r₂.length := by
      simpa only [SimpleGraph.Walk.length_reverse] using hlen₂
    omega

/-- The spine map `m ↦ Sum.inl m` is an infinite geodesic in `groveGraph G x`. -/
theorem isInfiniteGeodesic_groveGraph_spine {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n))
    (x : ∀ n, W n) :
    IsInfiniteGeodesic (groveGraph G x) (fun m : ℕ ↦ (Sum.inl m : GroveVert W)) := by
  rw [isInfiniteGeodesic_iff]
  intro a b hab
  rw [dist_groveGraph_spine]; omega

/-- Whenever `groveIndex z < groveIndex y`, the Busemann function centered at `y` on
`groveGraph G x` already equals `groveHorofunction G x` at `z`. -/
theorem busemannFun_groveGraph_eq_of_lt {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n))
    (x : ∀ n, W n) (hG : ∀ n, (G n).Connected) {y z : GroveVert W}
    (hlt : groveIndex z < groveIndex y) :
    busemannFun (groveGraph G x) (.inl 0) y z = groveHorofunction G x z := by
  have h0 : groveIndex (.inl 0 : GroveVert W) < groveIndex y := by
    simp only [groveIndex_inl]; omega
  rw [busemannFun_apply, dist_groveGraph_of_lt G x hG hlt, dist_groveGraph_of_lt G x hG h0]
  simp only [groveIndex_inl, dist_groveGraph_spine, SimpleGraph.dist_self, add_zero,
    Nat.cast_zero, sub_zero, Int.natAbs_natCast]
  have h1 : Int.natAbs ((groveIndex y : ℤ) - (groveIndex z : ℤ)) =
      groveIndex y - groveIndex z := by omega
  rw [h1, groveHorofunction_apply]
  push_cast
  rw [Nat.cast_sub hlt.le]
  ring

/-- Limit formula `groveHorofunction G x z = lim_{m → ∞} (d(m, z) - m)` on `groveGraph G x`. -/
theorem tendsto_groveGraph_spine_busemann {W : ℕ → Type*} (G : ∀ n, SimpleGraph (W n))
    (x : ∀ n, W n) (hG : ∀ n, (G n).Connected) (z : GroveVert W) :
    Tendsto (fun m : ℕ ↦ ((groveGraph G x).dist (.inl m) z : ℝ) - (m : ℝ))
      atTop (𝓝 (groveHorofunction G x z)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (groveIndex z)] with m hm
  have hlt : groveIndex z < groveIndex (Sum.inl m : GroveVert W) := by
    simpa only [groveIndex_inl] using hm
  have hb := busemannFun_groveGraph_eq_of_lt G x hG hlt
  rw [busemannFun_apply, dist_groveGraph_spine] at hb
  simpa only [Int.cast_zero, sub_zero, Int.natAbs_natCast, SimpleGraph.dist_self, Nat.cast_zero,
    sub_zero] using hb.symm

private lemma grove_ball_finite {W : ℕ → Type*} [∀ n, Finite (W n)]
    (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n) (hG : ∀ n, (G n).Connected) (r : ℕ) :
    {v : GroveVert W | (groveGraph G x).dist v (.inl 0) ≤ r}.Finite := by
  have hconn := connected_groveGraph G x hG
  let S_inl : Set (GroveVert W) := Sum.inl '' (Finset.range (r + 1) : Set ℕ)
  let S_inr : Set (GroveVert W) :=
    ⋃ n ∈ (Finset.range (r + 1) : Set ℕ),
      Set.range (fun w : W n ↦ (Sum.inr ⟨n, w⟩ : GroveVert W))
  have hfin : (S_inl ∪ S_inr).Finite :=
    ((Finset.range (r + 1)).finite_toSet.image _).union
      ((Finset.range (r + 1)).finite_toSet.biUnion fun n _ ↦ Set.finite_range _)
  refine hfin.subset fun v hv ↦ ?_
  change (groveGraph G x).dist v (.inl 0) ≤ r at hv
  obtain ⟨p, hp⟩ := (hconn v (.inl 0)).exists_walk_length_eq_dist
  have hidx : groveIndex v ≤ r := by
    have hdiff := walk_length_ge_index_diff p
    rw [groveIndex_inl] at hdiff; omega
  cases v with
  | inl n =>
    rw [groveIndex_inl] at hidx
    exact Or.inl ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
  | inr nw =>
    rcases nw with ⟨n, w⟩
    rw [groveIndex_inr] at hidx
    exact Or.inr (Set.mem_iUnion₂.mpr
      ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), w, rfl⟩)

/-- For every sequence of finite connected graphs `(G n)_{n ∈ ℕ}` with basepoints `x n : W n`, the
horofunction boundary, Busemann boundary, and set of Busemann points of `groveGraph G x` at
`Sum.inl 0` all collapse to the singleton `{groveHorofunction G x}`. -/
theorem horoboundary_groveGraph_eq_singleton {W : ℕ → Type*} [∀ n, Finite (W n)]
    (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n) (hG : ∀ n, (G n).Connected) :
    horoboundary (groveGraph G x) (.inl 0) = {groveHorofunction G x} ∧
      busemannBoundary (groveGraph G x) (.inl 0) = {groveHorofunction G x} ∧
      busemannPoints (groveGraph G x) (.inl 0) = {groveHorofunction G x} := by
  let Γ := groveGraph G x
  let o : GroveVert W := .inl 0
  let h₀ : GroveVert W → ℝ := groveHorofunction G x
  have hh₀_at_inl : ∀ m : ℕ, h₀ (.inl m) = -(m : ℝ) := fun m ↦ by
    simp only [h₀, groveHorofunction_apply, groveIndex_inl, SimpleGraph.dist_self, Int.ofNat_zero,
      Int.cast_zero, zero_sub, Int.cast_natCast]
  have hh₀_not_range : h₀ ∉ Set.range (busemannFun Γ o) := by
    rintro ⟨y, hy⟩
    let m : ℕ := Γ.dist y o + 1
    have hval := congrFun hy (.inl m)
    rw [busemannFun_apply, hh₀_at_inl m] at hval
    have hm_cast : (m : ℝ) = (Γ.dist y o : ℝ) + 1 := by exact_mod_cast rfl
    linarith [Nat.cast_nonneg (α := ℝ) (Γ.dist y (.inl m))]
  have hh₀_pts : h₀ ∈ busemannPoints Γ o := by
    refine mem_busemannPoints_iff.mpr
      ⟨fun m : ℕ ↦ (Sum.inl m : GroveVert W), isInfiniteGeodesic_groveGraph_spine G x,
        tendsto_pi_nhds.mpr fun z ↦ tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (groveIndex z)] with m hm
    exact (busemannFun_groveGraph_eq_of_lt G x hG
      (by simpa only [groveIndex_inl] using hm)).symm
  have hpts_sub_horo : busemannPoints Γ o ⊆ horoboundary Γ o := by
    intro h hh
    obtain ⟨γ, hγ, hlim⟩ := mem_busemannPoints_iff.mp hh
    refine mem_horoboundary_iff.mpr
      ⟨horofunctionClosure_def Γ o ▸
        mem_closure_of_tendsto hlim (Eventually.of_forall fun t ↦ ⟨γ t, rfl⟩), ?_⟩
    rintro ⟨z, rfl⟩
    let s : ℕ := Γ.dist (γ 0) o + Γ.dist z o + 1
    have hconn := connected_groveGraph G x hG
    have hle : ∀ t ≥ s, busemannFun Γ o (γ t) (γ s) ≤ (Γ.dist (γ 0) o : ℝ) - (s : ℝ) := by
      intro t hst
      have hts : Γ.dist (γ t) (γ s) = t - s := (isInfiniteGeodesic_iff.mp hγ) hst
      have ht0 : Γ.dist (γ t) (γ 0) = t := by
        simpa only [Nat.sub_zero] using (isInfiniteGeodesic_iff.mp hγ) (Nat.zero_le t)
      have htri : Γ.dist (γ t) (γ 0) ≤ Γ.dist (γ t) o + Γ.dist (γ 0) o := by
        have htri' := hconn.dist_triangle (u := γ t) (v := o) (w := γ 0)
        rw [SimpleGraph.dist_comm (u := o) (v := γ 0)] at htri'
        exact htri'
      have hle_nat : Γ.dist (γ t) (γ s) + s ≤ Γ.dist (γ t) o + Γ.dist (γ 0) o := by omega
      rw [busemannFun_apply]
      have hle_real : (Γ.dist (γ t) (γ s) : ℝ) + (s : ℝ) ≤
          (Γ.dist (γ t) o : ℝ) + (Γ.dist (γ 0) o : ℝ) := by exact_mod_cast hle_nat
      linarith
    have hlim_s : Tendsto (fun t ↦ busemannFun Γ o (γ t) (γ s)) atTop
        (𝓝 (busemannFun Γ o z (γ s))) :=
      (continuous_apply (γ s)).continuousAt.tendsto.comp hlim
    have hbound := le_of_tendsto hlim_s (eventually_atTop.mpr ⟨s, hle⟩)
    rw [busemannFun_apply] at hbound
    have hs_cast : (s : ℝ) = (Γ.dist (γ 0) o : ℝ) + (Γ.dist z o : ℝ) + 1 := by exact_mod_cast rfl
    linarith [Nat.cast_nonneg (α := ℝ) (Γ.dist z (γ s))]
  have hhoro_sub : horoboundary Γ o ⊆ {h₀} := by
    intro h hh
    obtain ⟨hh_cl, hh_not_range⟩ := mem_horoboundary_iff.mp hh
    rw [Set.mem_singleton_iff]
    ext z
    by_contra hne
    let R : ℕ := groveIndex z
    let B : Set (GroveVert W) :=
      (Sum.inl '' (Finset.range (R + 1) : Set ℕ)) ∪
        ⋃ n ∈ (Finset.range (R + 1) : Set ℕ),
          Set.range (fun w : W n ↦ (Sum.inr ⟨n, w⟩ : GroveVert W))
    have hB_fin : B.Finite :=
      ((Finset.range (R + 1)).finite_toSet.image _).union
        ((Finset.range (R + 1)).finite_toSet.biUnion fun n _ ↦ Set.finite_range _)
    let U : Set (GroveVert W → ℝ) :=
      {f | |f z - h z| < (1 : ℝ) / 2} ∩ (busemannFun Γ o '' B)ᶜ
    have hU_open : IsOpen U :=
      (isOpen_lt (continuous_abs.comp ((continuous_apply z).sub continuous_const))
        continuous_const).inter (hB_fin.image _).isClosed.isOpen_compl
    have hhU : h ∈ U := ⟨by simp, fun ⟨y, _, hy⟩ ↦ hh_not_range ⟨y, hy⟩⟩
    have hh_cl' := hh_cl
    rw [horofunctionClosure_def] at hh_cl'
    obtain ⟨_, ⟨hf_close, hf_notB⟩, y, rfl⟩ := mem_closure_iff.mp hh_cl' U hU_open hhU
    have hy_gt : groveIndex z < groveIndex y := by
      by_contra! hle
      refine hf_notB ⟨y, ?_, rfl⟩
      cases y with
      | inl n =>
        rw [groveIndex_inl] at hle
        exact Or.inl ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp [R]; omega)), rfl⟩
      | inr nw =>
        rcases nw with ⟨n, w⟩
        rw [groveIndex_inr] at hle
        exact Or.inr (Set.mem_iUnion₂.mpr
          ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp [R]; omega)), w, rfl⟩)
    change |busemannFun Γ o y z - h z| < (1 : ℝ) / 2 at hf_close
    rw [busemannFun_groveGraph_eq_of_lt G x hG hy_gt] at hf_close
    have hf_close' : |h₀ z - h z| < (1 : ℝ) / 2 := hf_close
    obtain ⟨mz, hmz⟩ := mem_range_intCast_of_mem_horofunctionClosure hh_cl z
    obtain ⟨mg, hmg⟩ : h₀ z ∈ Set.range ((↑) : ℤ → ℝ) :=
      ⟨((groveGraph G x).dist (.inl (groveIndex z)) z : ℤ) - (groveIndex z : ℤ),
        by simp only [h₀, groveHorofunction_apply, Int.cast_sub, Int.cast_natCast]⟩
    rw [← hmz, ← hmg] at hf_close' hne
    have hlt1 : |((mg - mz : ℤ) : ℝ)| < (1 : ℝ) := by
      simpa only [Int.cast_sub] using hf_close'.trans (by norm_num)
    have hlt_int : |(mg - mz : ℤ)| < 1 := by exact_mod_cast hlt1
    have hmg_eq : mg = mz := by
      have := (abs_lt.mp hlt_int).1; have := (abs_lt.mp hlt_int).2; omega
    exact hne (congrArg Int.cast hmg_eq.symm)
  have hsing_pts : {h₀} ⊆ busemannPoints Γ o := Set.singleton_subset_iff.mpr hh₀_pts
  have hpts_eq : busemannPoints Γ o = {h₀} :=
    Set.Subset.antisymm (hpts_sub_horo.trans hhoro_sub) hsing_pts
  have hhoro_eq : horoboundary Γ o = {h₀} :=
    Set.Subset.antisymm hhoro_sub (hsing_pts.trans hpts_sub_horo)
  have hbdy_eq : busemannBoundary Γ o = {h₀} := by
    rw [busemannBoundary_def, hpts_eq, closure_singleton]
  exact ⟨hhoro_eq, hbdy_eq, hpts_eq⟩

/-- **Arbitrary-growth grove graph with singleton horofunction boundary**: for every prescribed
function `f : ℕ → ℕ`, attaching complete graphs `⊤` on `Fin (f (n + 2) + 1)` produces a connected
locally-ball-finite grove graph whose horofunction boundary has cardinality `1` while closed metric
balls satisfy `f r ≤ |B(o, r)|` for every `r ≥ 2` (in particular refuting the converse of
linear-growth finiteness on general graphs). -/
theorem exists_groveGraph_horoboundary_encard_eq_one_and_ball_ge (f : ℕ → ℕ) :
    ∃ (W : ℕ → Type) (_ : ∀ n, Finite (W n)) (G : ∀ n, SimpleGraph (W n)) (x : ∀ n, W n),
      (groveGraph G x).Connected ∧
      (∀ r : ℕ, {v : GroveVert W | (groveGraph G x).dist v (.inl 0) ≤ r}.Finite) ∧
      (horoboundary (groveGraph G x) (.inl 0)).encard = 1 ∧
      (busemannBoundary (groveGraph G x) (.inl 0)).encard = 1 ∧
      ∀ r ≥ 2, f r ≤ {v : GroveVert W | (groveGraph G x).dist v (.inl 0) ≤ r}.ncard := by
  let W : ℕ → Type := fun n ↦ Fin (f (n + 2) + 1)
  let G : ∀ n, SimpleGraph (W n) := fun _ ↦ ⊤
  let x : ∀ n, W n := fun _ ↦ ⟨0, Nat.zero_lt_succ _⟩
  have hG : ∀ n, (G n).Connected := fun n ↦ by
    have : Nonempty (W n) := ⟨x n⟩
    exact SimpleGraph.connected_top
  have hconn := connected_groveGraph G x hG
  have hballs := grove_ball_finite G x hG
  have hsing := horoboundary_groveGraph_eq_singleton G x hG
  refine ⟨W, inferInstance, G, x, hconn, hballs, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [hsing.1, Set.encard_singleton]
  · rw [hsing.2.1, Set.encard_singleton]
  · let n : ℕ := r - 2
    have hnr : n + 2 = r := by omega
    obtain ⟨p, hp⟩ := spine_walk_from_zero G x n
    let emb : W n → GroveVert W := fun w ↦ Sum.inr ⟨n, w⟩
    have hemb_inj : Function.Injective emb := fun _ _ h ↦
      eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2
    have hsub : Set.range emb ⊆ {v : GroveVert W | (groveGraph G x).dist v (.inl 0) ≤ r} := by
      rintro _ ⟨w, rfl⟩
      change (groveGraph G x).dist (.inr ⟨n, w⟩) (.inl 0) ≤ r
      have hbridge : (groveGraph G x).Adj (.inr ⟨n, x n⟩) (.inl n) :=
        (groveGraph_adj G x _ _).mpr (GroveAdj.bridge_in n)
      by_cases hw : w = x n
      · subst hw
        have hlen : (SimpleGraph.Walk.cons hbridge p.reverse).length = n + 1 := by
          rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse, hp]
        exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons hbridge p.reverse)).trans (by omega)
      · have hleaf : (groveGraph G x).Adj (.inr ⟨n, w⟩) (.inr ⟨n, x n⟩) :=
          (groveGraph_adj G x _ _).mpr (GroveAdj.leaf ((SimpleGraph.top_adj _ _).mpr hw))
        have hlen :
            (SimpleGraph.Walk.cons hleaf (SimpleGraph.Walk.cons hbridge p.reverse)).length =
              n + 2 :=
          by rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_reverse, hp]
        exact (SimpleGraph.dist_le
          (SimpleGraph.Walk.cons hleaf (SimpleGraph.Walk.cons hbridge p.reverse))).trans (by omega)
    have hcard_range : (Set.range emb).ncard = f r + 1 := by
      rw [Set.ncard_range_of_injective hemb_inj, Nat.card_eq_fintype_card, Fintype.card_fin, hnr]
    have hcard_le := Set.ncard_le_ncard hsub (hballs r)
    rw [hcard_range] at hcard_le
    exact (Nat.le_succ (f r)).trans hcard_le

end Papers.arxiv_2305_02303

end
