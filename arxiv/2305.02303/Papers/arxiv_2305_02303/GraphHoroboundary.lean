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

public import Papers.arxiv_2305_02303.Defs

/-!
# Graph Horofunctions, Geodesics, and Busemann Boundaries

Foundational horofunction compactification, finite and infinite geodesic theory, König's lemma
for infinite geodesics, and Busemann boundary properties on connected simple graphs for Liran
Ron-George and Ariel Yadin, *Groups with finitely many Busemann points* (`arXiv:2305.02303v1`,
`finite_Buseman_boundary-arxiv.tex`), covering Section 1.1 and
Lemma 3.2 (`\label{lem:geodesics}`).

All declarations live strictly in `namespace Papers.«arxiv-2305.02303»`.
-/

public section

namespace Papers.arxiv_2305_02303

open Filter Function Set SimpleGraph
open scoped Pointwise Topology

/-! ### 1. Connected Graph Distance Helpers and Horofunction Space -/

section HorofunctionSpace

variable {V : Type*}

/-- Reverse triangle inequality in `ℝ` for the shortest-walk distance of a connected simple graph:
`|(Γ.dist u w : ℝ) - (Γ.dist v w : ℝ)| ≤ (Γ.dist u v : ℝ)`. -/
theorem abs_dist_sub_le {Γ : SimpleGraph V} (hconn : Γ.Connected) (u v w : V) :
    |(Γ.dist u w : ℝ) - (Γ.dist v w : ℝ)| ≤ (Γ.dist u v : ℝ) := by
  have h₁ : (Γ.dist u w : ℝ) ≤ (Γ.dist u v : ℝ) + (Γ.dist v w : ℝ) := by
    exact_mod_cast hconn.dist_triangle (u := u) (v := v) (w := w)
  have h₂ : (Γ.dist v w : ℝ) ≤ (Γ.dist u v : ℝ) + (Γ.dist u w : ℝ) := by
    rw [SimpleGraph.dist_comm (u := u) (v := v)]
    exact_mod_cast hconn.dist_triangle (u := v) (v := u) (w := w)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pointwise bound `|h x| ≤ Γ.dist x o` for any `h ∈ horofunctionSpace Γ o`. -/
theorem abs_apply_le_dist_of_mem_horofunctionSpace {Γ : SimpleGraph V} {o : V} {h : V → ℝ}
    (hh : h ∈ horofunctionSpace Γ o) (x : V) : |h x| ≤ (Γ.dist x o : ℝ) := by
  rw [mem_horofunctionSpace_iff] at hh
  simpa only [hh.1, sub_zero] using hh.2 x o

/-- `horofunctionSpace Γ o` is closed in `V → ℝ` with the topology of pointwise convergence. -/
theorem isClosed_horofunctionSpace (Γ : SimpleGraph V) (o : V) :
    IsClosed (horofunctionSpace Γ o) := by
  have heq : horofunctionSpace Γ o =
      {h : V → ℝ | h o = 0} ∩
        ⋂ (x : V) (y : V), {h : V → ℝ | |h x - h y| ≤ (Γ.dist x y : ℝ)} := by
    ext h; simp [mem_horofunctionSpace_iff]
  rw [heq]
  refine (isClosed_eq (continuous_apply o) continuous_const).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_)
  exact isClosed_le (continuous_abs.comp ((continuous_apply x).sub (continuous_apply y)))
    continuous_const

/-- `horofunctionSpace Γ o` is compact in the topology of pointwise convergence (Tychonoff). -/
theorem isCompact_horofunctionSpace (Γ : SimpleGraph V) (o : V) :
    IsCompact (horofunctionSpace Γ o) :=
  (isCompact_univ_pi fun x : V ↦ isCompact_Icc (a := -(Γ.dist x o : ℝ))
    (b := (Γ.dist x o : ℝ))).of_isClosed_subset (isClosed_horofunctionSpace Γ o) fun _ hh x _ ↦
    abs_le.mp (abs_apply_le_dist_of_mem_horofunctionSpace hh x)

/-- Every Busemann function vanishes at the basepoint `o`. -/
theorem busemannFun_base (Γ : SimpleGraph V) (o z : V) : busemannFun Γ o z o = 0 := by
  rw [busemannFun_apply, sub_self]

/-- On a connected graph `Γ`, every Busemann function `busemannFun Γ o z` belongs to
`horofunctionSpace Γ o`. -/
theorem busemannFun_mem_horofunctionSpace {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o z : V) : busemannFun Γ o z ∈ horofunctionSpace Γ o := by
  rw [mem_horofunctionSpace_iff]
  refine ⟨busemannFun_base Γ o z, fun x y ↦ ?_⟩
  simp only [busemannFun_apply, sub_sub_sub_cancel_right]
  rw [SimpleGraph.dist_comm (u := z) (v := x), SimpleGraph.dist_comm (u := z) (v := y)]
  exact abs_dist_sub_le hconn x y z

/-- On a connected graph `Γ`, the Busemann map `z ↦ busemannFun Γ o z` is injective. -/
theorem busemannFun_injective {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) : Function.Injective (busemannFun Γ o) := by
  intro x y h
  have hx := congrFun h x; have hy := congrFun h y
  simp only [busemannFun_apply, SimpleGraph.dist_self, Nat.cast_zero, zero_sub] at hx hy
  rw [SimpleGraph.dist_comm (u := y) (v := x)] at hx
  exact hconn.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp (by linarith : (Γ.dist x y : ℝ) = 0))

/-- `horofunctionClosure Γ o` is closed in `V → ℝ`. -/
theorem isClosed_horofunctionClosure (Γ : SimpleGraph V) (o : V) :
    IsClosed (horofunctionClosure Γ o) := by
  rw [horofunctionClosure_def]
  exact isClosed_closure

/-- Every Busemann function `busemannFun Γ o z` lies in `horofunctionClosure Γ o`. -/
theorem busemannFun_mem_horofunctionClosure (Γ : SimpleGraph V) (o z : V) :
    busemannFun Γ o z ∈ horofunctionClosure Γ o := by
  rw [horofunctionClosure_def]
  exact subset_closure ⟨z, rfl⟩

/-- On a connected graph `Γ`, `horofunctionClosure Γ o` is contained in `horofunctionSpace Γ o`. -/
theorem horofunctionClosure_subset_horofunctionSpace {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) : horofunctionClosure Γ o ⊆ horofunctionSpace Γ o := by
  rw [horofunctionClosure_def]
  exact closure_minimal (by rintro _ ⟨z, rfl⟩; exact busemannFun_mem_horofunctionSpace hconn o z)
    (isClosed_horofunctionSpace Γ o)

/-- On a connected graph `Γ`, `horofunctionClosure Γ o` is compact. -/
theorem isCompact_horofunctionClosure {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) : IsCompact (horofunctionClosure Γ o) :=
  (isCompact_horofunctionSpace Γ o).of_isClosed_subset (isClosed_horofunctionClosure Γ o)
    (horofunctionClosure_subset_horofunctionSpace hconn o)

/-- `horoboundary Γ o` is contained in `horofunctionClosure Γ o`. -/
theorem horoboundary_subset_horofunctionClosure (Γ : SimpleGraph V) (o : V) :
    horoboundary Γ o ⊆ horofunctionClosure Γ o := by
  rw [horoboundary_def]
  exact Set.sdiff_subset

/-- On a connected graph `Γ`, every horofunction lies in `horofunctionSpace Γ o`. -/
theorem horoboundary_subset_horofunctionSpace {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) : horoboundary Γ o ⊆ horofunctionSpace Γ o :=
  (horoboundary_subset_horofunctionClosure Γ o).trans
    (horofunctionClosure_subset_horofunctionSpace hconn o)

/-- Principal Busemann functions `busemannFun Γ o z` do not belong to `horoboundary Γ o`. -/
theorem busemannFun_notMem_horoboundary (Γ : SimpleGraph V) (o z : V) :
    busemannFun Γ o z ∉ horoboundary Γ o := by
  rw [mem_horoboundary_iff]
  exact fun h ↦ h.2 ⟨z, rfl⟩

/-! ### 2. Integer-Valuedness and Discrete Stabilization -/

private lemma isClosed_range_intCast : IsClosed (Set.range ((↑) : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro r hr
  refine ⟨Set.Ioo (⌊r⌋ : ℝ) ((⌊r⌋ : ℝ) + 1), ?_, isOpen_Ioo, ?_⟩
  · rintro _ hx ⟨k, rfl⟩
    have hk1 : ⌊r⌋ < k := by exact_mod_cast hx.1
    have hk2 : k < ⌊r⌋ + 1 := by exact_mod_cast hx.2
    omega
  · exact ⟨lt_of_le_of_ne (Int.floor_le r) fun heq ↦ hr ⟨⌊r⌋, heq⟩, Int.lt_floor_add_one r⟩

private lemma eq_of_mem_range_intCast_of_abs_sub_lt_one {a b : ℝ}
    (ha : a ∈ Set.range ((↑) : ℤ → ℝ)) (hb : b ∈ Set.range ((↑) : ℤ → ℝ))
    (h : |a - b| < 1) : a = b := by
  rcases ha with ⟨m, rfl⟩
  rcases hb with ⟨n, rfl⟩
  have hlt : |(m - n : ℤ)| < (1 : ℤ) := by
    have hr : |((m - n : ℤ) : ℝ)| < (1 : ℝ) := by simpa only [Int.cast_sub] using h
    exact_mod_cast hr
  have hzero : m - n = 0 := by
    have h1 := (abs_lt.mp hlt).1
    have h2 := (abs_lt.mp hlt).2
    omega
  exact congrArg Int.cast (sub_eq_zero.mp hzero)

/-- Every function in `horofunctionClosure Γ o` takes integer values at every vertex `x : V`. -/
theorem mem_range_intCast_of_mem_horofunctionClosure {Γ : SimpleGraph V} {o : V} {h : V → ℝ}
    (hh : h ∈ horofunctionClosure Γ o) (x : V) : h x ∈ Set.range ((↑) : ℤ → ℝ) := by
  rw [horofunctionClosure_def] at hh
  have hcl : IsClosed {f : V → ℝ | f x ∈ Set.range ((↑) : ℤ → ℝ)} :=
    isClosed_range_intCast.preimage (continuous_apply x)
  exact closure_minimal (by rintro _ ⟨z, rfl⟩; exact ⟨(Γ.dist z x : ℤ) - (Γ.dist z o : ℤ),
    by simp [busemannFun_apply]⟩) hcl hh

/-- Every horofunction in `horoboundary Γ o` is integer-valued. -/
theorem mem_range_intCast_of_mem_horoboundary {Γ : SimpleGraph V} {o : V} {h : V → ℝ}
    (hh : h ∈ horoboundary Γ o) (x : V) : h x ∈ Set.range ((↑) : ℤ → ℝ) :=
  mem_range_intCast_of_mem_horofunctionClosure (horoboundary_subset_horofunctionClosure Γ o hh) x

/-- Because Busemann functions are integer-valued, pointwise convergence `b_{z_a} → h` implies
eventual exact equality `b_{z_a}(y) = h(y)` on any finite set of vertices `F`. -/
theorem eventually_busemannFun_eq_of_tendsto {α : Type*} {l : Filter α} {Γ : SimpleGraph V}
    {o : V} {z : α → V} {h : V → ℝ} (hlim : Tendsto (fun a ↦ busemannFun Γ o (z a)) l (𝓝 h))
    {F : Set V} (hF : F.Finite) : ∀ᶠ a in l, ∀ y ∈ F, busemannFun Γ o (z a) y = h y := by
  by_cases hbot : l = ⊥
  · subst hbot; simp
  have : NeBot l := ⟨hbot⟩
  have hh_mem : h ∈ horofunctionClosure Γ o := by
    rw [horofunctionClosure_def]
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun a ↦ ⟨z a, rfl⟩)
  refine (eventually_all_finite hF).mpr fun y _ ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp ((continuous_apply y).continuousAt.tendsto.comp hlim)
    (1 / 2) (by positivity)] with a ha
  rw [Real.dist_eq] at ha
  exact eq_of_mem_range_intCast_of_abs_sub_lt_one
    ⟨(Γ.dist (z a) y : ℤ) - (Γ.dist (z a) o : ℤ), by simp [busemannFun_apply]⟩
    (mem_range_intCast_of_mem_horofunctionClosure hh_mem y) (ha.trans (by norm_num))

/-- For any `h ∈ horofunctionClosure Γ o` and finite set `F : Set V`, there exists `z : V` such
that `busemannFun Γ o z` agrees identically with `h` on `F`. -/
theorem exists_busemannFun_eq_on_finite {Γ : SimpleGraph V} {o : V} {h : V → ℝ}
    (hh : h ∈ horofunctionClosure Γ o) {F : Set V} (hF : F.Finite) :
    ∃ z : V, ∀ y ∈ F, busemannFun Γ o z y = h y := by
  have hh' : h ∈ closure (Set.range (busemannFun Γ o)) := by
    rwa [horofunctionClosure_def] at hh
  have hU_open : IsOpen (⋂ y ∈ F, {f : V → ℝ | |f y - h y| < (1 : ℝ) / 2}) :=
    hF.isOpen_biInter fun y _ ↦
      isOpen_lt (continuous_abs.comp ((continuous_apply y).sub continuous_const)) continuous_const
  obtain ⟨_, hmemU, z, rfl⟩ :=
    mem_closure_iff.mp hh' _ hU_open (Set.mem_iInter₂.mpr fun _ _ ↦ by simp)
  exact ⟨z, fun y hy ↦ eq_of_mem_range_intCast_of_abs_sub_lt_one
    ⟨(Γ.dist z y : ℤ) - (Γ.dist z o : ℤ), by simp [busemannFun_apply]⟩
    (mem_range_intCast_of_mem_horofunctionClosure hh y)
    ((Set.mem_iInter₂.mp hmemU y hy :).trans (by norm_num))⟩

/-! ### 3. Finite and Infinite Graph Geodesics, König's Lemma, and Geodesic Limits -/

/-- Symmetric distance evaluation along a finite geodesic for `i ≤ n` and `j ≤ n`. -/
theorem IsFiniteGeodesic.dist_eq_natAbs {Γ : SimpleGraph V} {n : ℕ} {γ : ℕ → V}
    (hγ : IsFiniteGeodesic Γ n γ) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    Γ.dist (γ i) (γ j) = Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  rw [isFiniteGeodesic_iff] at hγ
  rcases le_total j i with hji | hij
  · rw [hγ hji hi]; omega
  · rw [SimpleGraph.dist_comm, hγ hij hj]; omega

/-- In a connected graph `Γ`, any two vertices `u, v : V` are joined by a finite geodesic of length
`Γ.dist u v`. -/
theorem exists_isFiniteGeodesic {Γ : SimpleGraph V} (hconn : Γ.Connected) (u v : V) :
    ∃ γ : ℕ → V, IsFiniteGeodesic Γ (Γ.dist u v) γ ∧ γ 0 = u ∧ γ (Γ.dist u v) = v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  refine ⟨p.getVert, ?_, p.getVert_zero, hp ▸ p.getVert_length⟩
  rw [isFiniteGeodesic_iff]
  have hstep : ∀ {a b : ℕ}, a ≤ b → b ≤ p.length → Γ.dist (p.getVert a) (p.getVert b) ≤ b - a := by
    intro a b hab hblen; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc] at hblen ⊢
      have had : a + d < p.length := by omega
      have hadj := SimpleGraph.dist_eq_one_iff_adj.mpr (p.adj_getVert_succ had)
      have htri := hconn.dist_triangle (u := p.getVert a) (v := p.getVert (a + d))
        (w := p.getVert (a + d + 1))
      have hih := ih (Nat.le_add_right a d) had.le; omega
  intro m k hmk hkn; rw [← hp] at hkn
  have h1 := hstep (Nat.zero_le m) (hmk.trans hkn); have h2 := hstep hmk hkn
  have h3 := hstep hkn le_rfl
  have htri1 := hconn.dist_triangle (u := p.getVert 0) (v := p.getVert m) (w := p.getVert p.length)
  have htri2 := hconn.dist_triangle (u := p.getVert m) (v := p.getVert k) (w := p.getVert p.length)
  have hp_len : Γ.dist (p.getVert 0) (p.getVert p.length) = p.length := by
    rw [p.getVert_zero, p.getVert_length, hp]
  rw [SimpleGraph.dist_comm (u := p.getVert k) (v := p.getVert m)]; omega

/-- On a connected graph with finite metric balls around `o`, `horoboundary Γ o` is closed. -/
theorem isClosed_horoboundary_of_finite_balls {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {o : V} (hballs : ∀ r : ℕ, {x : V | Γ.dist x o ≤ r}.Finite) :
    IsClosed (horoboundary Γ o) := by
  rw [← closure_subset_iff_isClosed]; intro h hh
  rw [mem_horoboundary_iff]
  refine ⟨(isClosed_horofunctionClosure Γ o).closure_eq ▸
    closure_mono (horoboundary_subset_horofunctionClosure Γ o) hh, ?_⟩
  rintro ⟨z, rfl⟩
  let r : ℕ := Γ.dist z o + 1
  let B : Set V := {x : V | Γ.dist x o ≤ r}
  have hB_fin : B.Finite := hballs r
  have hU_open : IsOpen (⋂ y ∈ B, {f : V → ℝ | |f y - busemannFun Γ o z y| < (1 : ℝ) / 2}) :=
    hB_fin.isOpen_biInter fun y _ ↦
      isOpen_lt (continuous_abs.comp ((continuous_apply y).sub continuous_const)) continuous_const
  obtain ⟨ξ, hξU, hξ_horo⟩ :=
    mem_closure_iff.mp hh _ hU_open (Set.mem_iInter₂.mpr fun _ _ ↦ by simp)
  have hξ_eq : ∀ y ∈ B, ξ y = busemannFun Γ o z y := fun y hy ↦
    eq_of_mem_range_intCast_of_abs_sub_lt_one (mem_range_intCast_of_mem_horoboundary hξ_horo y)
      ⟨(Γ.dist z y : ℤ) - (Γ.dist z o : ℤ), by simp [busemannFun_apply]⟩
      ((Set.mem_iInter₂.mp hξU y hy :).trans (by norm_num))
  have hW_open : IsOpen
      ((⋂ y ∈ B, {f : V → ℝ | |f y - ξ y| < (1 : ℝ) / 2}) ∩ (busemannFun Γ o '' B)ᶜ) :=
    (hB_fin.isOpen_biInter fun y _ ↦
      isOpen_lt (continuous_abs.comp ((continuous_apply y).sub continuous_const))
        continuous_const).inter (hB_fin.image _).isClosed.isOpen_compl
  have hξ_cl : ξ ∈ closure (Set.range (busemannFun Γ o)) := by
    have h1 := (mem_horoboundary_iff.mp hξ_horo).1
    rwa [horofunctionClosure_def] at h1
  obtain ⟨_, ⟨hwB_close, hw_notB⟩, w, rfl⟩ := mem_closure_iff.mp hξ_cl _ hW_open
    ⟨Set.mem_iInter₂.mpr fun _ _ ↦ by simp,
      fun ⟨w, _, hw⟩ ↦ (mem_horoboundary_iff.mp hξ_horo).2 ⟨w, hw⟩⟩
  have hw_gt : r < Γ.dist w o := not_le.mp fun hle ↦ hw_notB ⟨w, hle, rfl⟩
  obtain ⟨γ, hγ, hγ0, hγw⟩ := exists_isFiniteGeodesic hconn o w
  rw [isFiniteGeodesic_iff] at hγ
  have hr_le : r ≤ Γ.dist o w := by rw [SimpleGraph.dist_comm (u := o) (v := w)]; exact hw_gt.le
  let x : V := γ r
  have hxB : x ∈ B := (by simpa only [hγ0, Nat.sub_zero] using hγ (Nat.zero_le r) hr_le :
    Γ.dist x o = r).le
  have hwx_eq : busemannFun Γ o w x = ξ x := eq_of_mem_range_intCast_of_abs_sub_lt_one
    ⟨(Γ.dist w x : ℤ) - (Γ.dist w o : ℤ), by simp [busemannFun_apply]⟩
    (mem_range_intCast_of_mem_horoboundary hξ_horo x)
    ((Set.mem_iInter₂.mp hwB_close x hxB :).trans (by norm_num))
  have hwx_val : busemannFun Γ o w x = -(r : ℝ) := by
    have hdw : Γ.dist w x = Γ.dist o w - r := by simpa only [hγw] using hγ hr_le le_rfl
    rw [busemannFun_apply, hdw, SimpleGraph.dist_comm (u := w) (v := o), Nat.cast_sub hr_le]; ring
  have hzx_val : busemannFun Γ o z x = -(r : ℝ) :=
    (hξ_eq x hxB).symm.trans (hwx_eq.symm.trans hwx_val)
  rw [busemannFun_apply] at hzx_val
  have hr_def : (r : ℝ) = (Γ.dist z o : ℝ) + 1 := by exact_mod_cast rfl
  linarith [Nat.cast_nonneg (α := ℝ) (Γ.dist z x)]

/-- Every prefix of an infinite geodesic is a finite geodesic. -/
theorem IsInfiniteGeodesic.isFiniteGeodesic {Γ : SimpleGraph V} {γ : ℕ → V}
    (hγ : IsInfiniteGeodesic Γ γ) (n : ℕ) : IsFiniteGeodesic Γ n γ := by
  rw [isInfiniteGeodesic_iff] at hγ
  rw [isFiniteGeodesic_iff]
  exact fun _ _ hmk _ ↦ hγ hmk

/-- Symmetric distance formula along an infinite geodesic:
`Γ.dist (γ i) (γ j) = Int.natAbs ((i : ℤ) - (j : ℤ))`. -/
theorem IsInfiniteGeodesic.dist_eq_natAbs {Γ : SimpleGraph V} {γ : ℕ → V}
    (hγ : IsInfiniteGeodesic Γ γ) (i j : ℕ) :
    Γ.dist (γ i) (γ j) = Int.natAbs ((i : ℤ) - (j : ℤ)) :=
  (hγ.isFiniteGeodesic (max i j)).dist_eq_natAbs (le_max_left i j) (le_max_right i j)

/-- Every infinite geodesic `γ` in a simple graph `Γ` is injective. -/
theorem IsInfiniteGeodesic.injective {Γ : SimpleGraph V} {γ : ℕ → V}
    (hγ : IsInfiniteGeodesic Γ γ) : Function.Injective γ := by
  intro i j hij
  have hd : Γ.dist (γ i) (γ j) = 0 := by rw [hij, SimpleGraph.dist_self]
  rw [hγ.dist_eq_natAbs] at hd; omega

/-- Graph isomorphisms preserve `IsInfiniteGeodesic`. -/
theorem isInfiniteGeodesic_comp_iso {W : Type*} {Γ : SimpleGraph V} {Γ' : SimpleGraph W}
    (f : Γ ≃g Γ') {γ : ℕ → V} (hγ : IsInfiniteGeodesic Γ γ) : IsInfiniteGeodesic Γ' (f ∘ γ) := by
  rw [isInfiniteGeodesic_iff] at hγ ⊢
  exact fun _ _ hmk ↦ by simp [hγ hmk]

/-- **König infinite geodesic existence**: every connected infinite graph `Γ` whose closed metric
balls around `o : V` are finite admits an infinite geodesic starting at `o`. -/
theorem exists_isInfiniteGeodesic_of_infinite {Γ : SimpleGraph V}
    [Infinite V] (hconn : Γ.Connected) {o : V}
    (hballs : ∀ r : ℕ, {x : V | Γ.dist x o ≤ r}.Finite) :
    ∃ γ : ℕ → V, IsInfiniteGeodesic Γ γ ∧ γ 0 = o := by
  let T : V → Set V := fun x ↦ {w : V | Γ.dist w o = Γ.dist x o + Γ.dist w x}
  have hT_root : (T o).Infinite :=
    (Set.ext fun w ↦ by simp [T] : T o = Set.univ).symm ▸ Set.infinite_univ
  have hstep : ∀ x : V, (T x).Infinite →
      ∃ y : V, Γ.dist y x = 1 ∧ Γ.dist y o = Γ.dist x o + 1 ∧ (T y).Infinite := by
    intro x hx_inf
    let N : Set V := {y : V | Γ.dist y x = 1 ∧ Γ.dist y o = Γ.dist x o + 1}
    have hN_fin : N.Finite := (hballs (Γ.dist x o + 1)).subset fun y hy ↦ hy.2.le
    have hcov : T x \ {x} ⊆ ⋃ y ∈ N, T y := by
      intro w ⟨hwT, hwx⟩
      have hpos : 1 ≤ Γ.dist x w := hconn.pos_dist_of_ne (Ne.symm hwx)
      obtain ⟨p, hp, hp0, hpw⟩ := exists_isFiniteGeodesic hconn x w
      rw [isFiniteGeodesic_iff] at hp
      let y : V := p 1
      have hyx : Γ.dist y x = 1 := by simpa only [hp0, Nat.sub_zero] using hp (Nat.zero_le 1) hpos
      have hwy : Γ.dist w y = Γ.dist x w - 1 := by simpa only [hpw] using hp hpos le_rfl
      have hwT' : Γ.dist w o = Γ.dist x o + Γ.dist x w := by
        change Γ.dist w o = Γ.dist x o + Γ.dist w x at hwT
        rwa [SimpleGraph.dist_comm (u := w) (v := x)] at hwT
      have hyo : Γ.dist y o = Γ.dist x o + 1 := by
        have h1 := hconn.dist_triangle (u := y) (v := x) (w := o)
        have h2 := hconn.dist_triangle (u := w) (v := y) (w := o)
        omega
      refine Set.mem_iUnion₂.mpr ⟨y, ⟨hyx, hyo⟩, ?_⟩
      change Γ.dist w o = Γ.dist y o + Γ.dist w y; omega
    by_contra! hnone
    exact (hx_inf.sdiff (Set.finite_singleton x))
      ((hN_fin.biUnion fun y hy ↦ hnone y hy.1 hy.2).subset hcov)
  let seq : ℕ → {x : V // (T x).Infinite} := Nat.rec ⟨o, hT_root⟩ fun _ s ↦
    ⟨Classical.choose (hstep s.1 s.2), (Classical.choose_spec (hstep s.1 s.2)).2.2⟩
  let γ : ℕ → V := fun n ↦ (seq n).1
  have hγ_adj : ∀ n : ℕ, Γ.dist (γ (n + 1)) (γ n) = 1 := fun n ↦
    (Classical.choose_spec (hstep (seq n).1 (seq n).2)).1
  have hγ_rad : ∀ n : ℕ, Γ.dist (γ n) o = n := fun n ↦ by
    induction n with
    | zero => exact SimpleGraph.dist_self
    | succ n ih => rw [(Classical.choose_spec (hstep (seq n).1 (seq n).2)).2.1, ih]
  refine ⟨γ, isInfiniteGeodesic_iff.mpr fun m k hmk ↦ le_antisymm ?_ ?_, rfl⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have htri := hconn.dist_triangle (u := γ (m + d + 1)) (v := γ (m + d)) (w := γ m)
      have hadj := hγ_adj (m + d); have hih := ih (Nat.le_add_right m d); omega
  · have htri := hconn.dist_triangle (u := γ k) (v := γ m) (w := o)
    rw [hγ_rad k, hγ_rad m] at htri; omega

private lemma exists_eventually_dist_sub_eq_of_isInfiniteGeodesic {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {γ : ℕ → V} (hγ : IsInfiniteGeodesic Γ γ) (z : V) :
    ∃ c : ℤ, ∀ᶠ t in atTop, (Γ.dist (γ t) z : ℤ) - (t : ℤ) = c := by
  rw [isInfiniteGeodesic_iff] at hγ
  let u : ℕ → ℤ := fun t ↦ (Γ.dist (γ t) z : ℤ) - (t : ℤ)
  have hanti : Antitone u := antitone_nat_of_succ_le fun t ↦ by
    have htri := hconn.dist_triangle (u := γ (t + 1)) (v := γ t) (w := z)
    have h1 : Γ.dist (γ (t + 1)) (γ t) = 1 := by simpa using hγ (Nat.le_succ t)
    dsimp only [u]; omega
  have hbdd : ∀ t : ℕ, -(Γ.dist z (γ 0) : ℤ) ≤ u t := fun t ↦ by
    have htri := hconn.dist_triangle (u := γ t) (v := z) (w := γ 0)
    have ht : Γ.dist (γ t) (γ 0) = t := by simpa using hγ (Nat.zero_le t)
    dsimp only [u]; omega
  let S : Set ℕ := Set.range fun t ↦ (u t + (Γ.dist z (γ 0) : ℤ)).toNat
  have hne : S.Nonempty := ⟨_, 0, rfl⟩
  obtain ⟨t₀, ht₀⟩ := Nat.sInf_mem hne
  refine ⟨u t₀, eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩⟩
  have hle : u t ≤ u t₀ := hanti ht
  have hmin : (u t₀ + (Γ.dist z (γ 0) : ℤ)).toNat ≤ (u t + (Γ.dist z (γ 0) : ℤ)).toNat := by
    have ht₀' : (u t₀ + (Γ.dist z (γ 0) : ℤ)).toNat = sInf S := ht₀
    rw [ht₀']; exact Nat.sInf_le ⟨t, rfl⟩
  have hb₀ := hbdd t₀
  have hbt := hbdd t
  dsimp only [u] at hle hmin hb₀ hbt ⊢
  omega

/-- For any infinite geodesic `γ` in a connected graph `Γ`, `busemannFun Γ o (γ t)` converges
pointwise as `t → ∞` to `geodesicLimit Γ o γ`. -/
theorem tendsto_busemannFun_geodesicLimit {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) {γ : ℕ → V} (hγ : IsInfiniteGeodesic Γ γ) :
    Tendsto (fun t ↦ busemannFun Γ o (γ t)) atTop (𝓝 (geodesicLimit Γ o γ)) := by
  refine tendsto_pi_nhds.mpr fun x ↦ ?_
  obtain ⟨cx, hcx⟩ := exists_eventually_dist_sub_eq_of_isInfiniteGeodesic hconn hγ x
  obtain ⟨co, hco⟩ := exists_eventually_dist_sub_eq_of_isInfiniteGeodesic hconn hγ o
  have hev : ∀ᶠ t in atTop, busemannFun Γ o (γ t) x = ((cx - co : ℤ) : ℝ) := by
    filter_upwards [hcx, hco] with t htx hto
    have h1 : (Γ.dist (γ t) x : ℤ) - (Γ.dist (γ t) o : ℤ) = cx - co := by omega
    simpa only [busemannFun_apply, Int.cast_sub, Int.cast_natCast] using
      congrArg (Int.cast (R := ℝ)) h1
  have hlim : Tendsto (fun t ↦ busemannFun Γ o (γ t) x) atTop (𝓝 ((cx - co : ℤ) : ℝ)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  simpa only [geodesicLimit_def, hlim.limUnder_eq] using hlim

/-- Along any infinite geodesic `γ` in a connected graph `Γ`,
`(geodesicLimit Γ o γ) (γ s) = (geodesicLimit Γ o γ) (γ 0) - (s : ℝ)` for every `s : ℕ`. -/
theorem geodesicLimit_apply_eq_sub {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) {γ : ℕ → V} (hγ : IsInfiniteGeodesic Γ γ) (s : ℕ) :
    geodesicLimit Γ o γ (γ s) = geodesicLimit Γ o γ (γ 0) - (s : ℝ) := by
  have hlim := tendsto_busemannFun_geodesicLimit hconn o hγ
  rw [isInfiniteGeodesic_iff] at hγ
  refine tendsto_nhds_unique ((continuous_apply (γ s)).continuousAt.tendsto.comp hlim)
    ((((continuous_apply (γ 0)).continuousAt.tendsto.comp hlim).sub_const (s : ℝ)).congr' ?_)
  filter_upwards [eventually_ge_atTop s] with t hst
  simp only [Function.comp_apply, busemannFun_apply, hγ hst, hγ (Nat.zero_le t), Nat.sub_zero,
    Nat.cast_sub hst]; ring

/-- For any infinite geodesic `γ` in a connected graph `Γ`, `geodesicLimit Γ o γ` belongs to the
horoboundary `horoboundary Γ o`. -/
theorem geodesicLimit_mem_horoboundary {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) {γ : ℕ → V} (hγ : IsInfiniteGeodesic Γ γ) :
    geodesicLimit Γ o γ ∈ horoboundary Γ o := by
  rw [mem_horoboundary_iff, horofunctionClosure_def]
  refine ⟨mem_closure_of_tendsto (tendsto_busemannFun_geodesicLimit hconn o hγ)
    (Eventually.of_forall fun t ↦ ⟨γ t, rfl⟩), fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨s, hs⟩ := exists_nat_gt (geodesicLimit Γ o γ (γ 0) + (Γ.dist z o : ℝ))
  have hval := geodesicLimit_apply_eq_sub hconn o hγ s
  rw [← hz] at hs; rw [← hz, busemannFun_apply] at hval
  linarith [Nat.cast_nonneg (α := ℝ) (Γ.dist z (γ s))]

/-- For any infinite geodesic `γ` in a connected graph `Γ`, there exists `t₀ : ℕ` such that
`geodesicLimit Γ o γ (γ t) = -(Γ.dist (γ t) o : ℝ)` for all `t ≥ t₀`. -/
theorem eventually_geodesicLimit_apply_eq_neg_dist {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) {γ : ℕ → V} (hγ : IsInfiniteGeodesic Γ γ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, geodesicLimit Γ o γ (γ t) = -(Γ.dist (γ t) o : ℝ) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (eventually_busemannFun_eq_of_tendsto
    (tendsto_busemannFun_geodesicLimit hconn o hγ) (Set.finite_singleton (γ 0)))
  refine ⟨t₀, fun t ht ↦ ?_⟩
  rw [geodesicLimit_apply_eq_sub hconn o hγ t, ← ht₀ t ht (γ 0) rfl, busemannFun_apply,
    (isInfiniteGeodesic_iff.mp hγ) (Nat.zero_le t), Nat.sub_zero]; ring

/-- If `γ` is an infinite geodesic in a connected graph `Γ` with `γ 0 = o`, then
`geodesicLimit Γ o γ (γ t) = -(t : ℝ)` for all `t : ℕ`. -/
theorem geodesicLimit_apply_eq_neg_of_zero_eq {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {o : V} {γ : ℕ → V} (hγ : IsInfiniteGeodesic Γ γ) (h0 : γ 0 = o)
    (t : ℕ) : geodesicLimit Γ o γ (γ t) = -(t : ℝ) := by
  have hbase : geodesicLimit Γ o γ o = 0 :=
    (mem_horofunctionSpace_iff.mp
      (horoboundary_subset_horofunctionSpace hconn o (geodesicLimit_mem_horoboundary hconn o hγ))).1
  rw [geodesicLimit_apply_eq_sub hconn o hγ t, h0, hbase, zero_sub]

/-- If two infinite geodesics `α, β` in a connected graph `Γ` have infinite vertex intersection
`{x : V | (∃ t, α t = x) ∧ (∃ k, β k = x)}`, then `geodesicLimit Γ o α = geodesicLimit Γ o β`. -/
theorem geodesicLimit_eq_of_infinite_inter {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) {α β : ℕ → V}
    (hα : IsInfiniteGeodesic Γ α) (hβ : IsInfiniteGeodesic Γ β)
    (hinf : {x : V | (∃ t : ℕ, α t = x) ∧ (∃ k : ℕ, β k = x)}.Infinite) :
    geodesicLimit Γ o α = geodesicLimit Γ o β := by
  ext y; by_contra hne
  obtain ⟨Nα, hNα⟩ := eventually_atTop.mp (eventually_busemannFun_eq_of_tendsto
    (tendsto_busemannFun_geodesicLimit hconn o hα) (Set.finite_singleton y))
  obtain ⟨Nβ, hNβ⟩ := eventually_atTop.mp (eventually_busemannFun_eq_of_tendsto
    (tendsto_busemannFun_geodesicLimit hconn o hβ) (Set.finite_singleton y))
  have hF_fin : ((α '' Finset.range Nα) ∪ (β '' Finset.range Nβ)).Finite :=
    ((Finset.range Nα).finite_toSet.image α).union ((Finset.range Nβ).finite_toSet.image β)
  obtain ⟨x, ⟨⟨t, rfl⟩, ⟨k, hβk⟩⟩, hx_notF⟩ := (hinf.sdiff hF_fin).nonempty
  have ht : Nα ≤ t := not_lt.mp fun hlt ↦
    hx_notF (Or.inl ⟨t, Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), rfl⟩)
  have hk : Nβ ≤ k := not_lt.mp fun hlt ↦
    hx_notF (Or.inr ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), hβk⟩)
  exact hne ((hNα t ht y rfl).symm.trans (hβk ▸ hNβ k hk y rfl))

/-- On a connected graph `Γ`, `h ∈ busemannPoints Γ o` iff `h = geodesicLimit Γ o γ` for some
infinite geodesic `γ`. -/
theorem mem_busemannPoints_iff_geodesicLimit {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {o : V} {h : V → ℝ} :
    h ∈ busemannPoints Γ o ↔ ∃ γ : ℕ → V, IsInfiniteGeodesic Γ γ ∧ geodesicLimit Γ o γ = h := by
  rw [mem_busemannPoints_iff]
  refine ⟨fun ⟨γ, hγ, hlim⟩ ↦ ⟨γ, hγ,
    tendsto_nhds_unique (tendsto_busemannFun_geodesicLimit hconn o hγ) hlim⟩, ?_⟩
  rintro ⟨γ, hγ, rfl⟩; exact ⟨γ, hγ, tendsto_busemannFun_geodesicLimit hconn o hγ⟩

/-- On a connected graph `Γ`, `geodesicLimit Γ o γ` is a Busemann point for every infinite geodesic
`γ`. -/
theorem geodesicLimit_mem_busemannPoints {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) {γ : ℕ → V} (hγ : IsInfiniteGeodesic Γ γ) :
    geodesicLimit Γ o γ ∈ busemannPoints Γ o := by
  rw [mem_busemannPoints_iff]
  exact ⟨γ, hγ, tendsto_busemannFun_geodesicLimit hconn o hγ⟩

/-- On a connected graph `Γ`, every Busemann point lies in the horoboundary `horoboundary Γ o`. -/
theorem busemannPoints_subset_horoboundary {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) : busemannPoints Γ o ⊆ horoboundary Γ o := fun _ hh ↦ by
  obtain ⟨γ, hγ, rfl⟩ := (mem_busemannPoints_iff_geodesicLimit hconn).mp hh
  exact geodesicLimit_mem_horoboundary hconn o hγ

/-- `busemannBoundary Γ o` is closed in `V → ℝ`. -/
theorem isClosed_busemannBoundary (Γ : SimpleGraph V) (o : V) :
    IsClosed (busemannBoundary Γ o) := by
  rw [busemannBoundary_def]
  exact isClosed_closure

/-- Every Busemann point belongs to `busemannBoundary Γ o`. -/
theorem busemannPoints_subset_busemannBoundary (Γ : SimpleGraph V) (o : V) :
    busemannPoints Γ o ⊆ busemannBoundary Γ o := by
  rw [busemannBoundary_def]
  exact subset_closure

/-- Whenever `busemannPoints Γ o` is finite, `busemannBoundary Γ o = busemannPoints Γ o`. -/
theorem busemannBoundary_eq_busemannPoints_of_finite {Γ : SimpleGraph V} {o : V}
    (hfin : (busemannPoints Γ o).Finite) : busemannBoundary Γ o = busemannPoints Γ o := by
  rw [busemannBoundary_def]
  exact hfin.isClosed.closure_eq

/-- `busemannBoundary Γ o` is finite if and only if `busemannPoints Γ o` is finite. -/
@[simp, grind =]
theorem busemannBoundary_finite_iff {Γ : SimpleGraph V} {o : V} :
    (busemannBoundary Γ o).Finite ↔ (busemannPoints Γ o).Finite := by
  exact ⟨fun h ↦ h.subset (busemannPoints_subset_busemannBoundary Γ o),
    fun h ↦ (busemannBoundary_eq_busemannPoints_of_finite h) ▸ h⟩

/-- On a connected graph `Γ`, `busemannBoundary Γ o ⊆ horofunctionClosure Γ o`. -/
theorem busemannBoundary_subset_horofunctionClosure {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (o : V) : busemannBoundary Γ o ⊆ horofunctionClosure Γ o := by
  rw [busemannBoundary_def]
  exact closure_minimal
    ((busemannPoints_subset_horoboundary hconn o).trans
      (horoboundary_subset_horofunctionClosure Γ o))
    (isClosed_horofunctionClosure Γ o)

/-- On a connected graph `Γ` with finite closed metric balls around `o`,
`busemannBoundary Γ o ⊆ horoboundary Γ o`. -/
theorem busemannBoundary_subset_horoboundary_of_finite_balls
    {Γ : SimpleGraph V} (hconn : Γ.Connected) {o : V}
    (hballs : ∀ r : ℕ, {x : V | Γ.dist x o ≤ r}.Finite) :
    busemannBoundary Γ o ⊆ horoboundary Γ o := by
  rw [busemannBoundary_def]
  exact closure_minimal (busemannPoints_subset_horoboundary hconn o)
    (isClosed_horoboundary_of_finite_balls hconn hballs)

/-- Every graph `Γ` satisfying `HasLinearGrowth Γ o` has finite closed metric balls around `o`. -/
theorem HasLinearGrowth.finite_closedBall {Γ : SimpleGraph V} {o : V}
    (hlin : HasLinearGrowth Γ o) (r : ℕ) : {x : V | Γ.dist x o ≤ r}.Finite := by
  rw [hasLinearGrowth_iff] at hlin
  obtain ⟨_, _, hball⟩ := hlin
  exact (hball r).1

end HorofunctionSpace

end Papers.arxiv_2305_02303

end
