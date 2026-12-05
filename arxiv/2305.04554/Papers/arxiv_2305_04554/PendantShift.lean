module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batmend Horoldagva, Chunlei Xu, "On Sombor
   Index of Graphs", arXiv:2305.04554, https://arxiv.org/abs/2305.04554. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04554.Defs
public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv

/-!
# Pendent-Path Shift, Karamata's Inequality, and Analytic Lemmas for arXiv:2305.04554

This module formalizes three core lemmas from Batmend Horoldagva and Chunlei Xu,
*"On Sombor Index of Graphs"* (`arXiv:2305.04554`):

- **Lemma 2.1 (`lemma31`, `main.tex:134-170`)**: `somborIndex_moveEdge_lt` (and its local-degree
  form `somborIndex_moveEdge_lt_of_degrees`), showing that moving a pendent path onto the pendent
  vertex of a distinct pendent path strictly decreases the Sombor index.
- **Lemma 3.3 (`lem-8`, `main.tex:259-263`)**: `karamata_strictConvexOn`, Karamata's inequality
  with the strict-convexity equality characterization on `TauCeti.MajorizedBy`, together with
  `strictConvexOn_sqrt_one_add_sq`.
- **Lemma 3.5 (`lemma54`, `main.tex:339-355`)**: `sombor_pendant_shift_ineq` and
  `sombor_pendant_shift_lt`, proving the monotonicity of `phiShift`.
-/

public section

namespace Papers.arxiv_2305_04554

open SimpleGraph Finset
open scoped Papers.arxiv_2305_04554

/-! ### 1. Lemma 2.1 (`lemma31`): Pendent path shift strictly decreases Sombor index -/

section Lemma21

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sqrt13_add_sqrt5_gt_two_sqrt8 :
    Real.sqrt 13 - Real.sqrt 8 - (Real.sqrt 8 - Real.sqrt 5) > 0 := by
  have h13 : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h8 : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have h65 : (8 : ℝ) < Real.sqrt 65 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmul : Real.sqrt 13 * Real.sqrt 5 = Real.sqrt 65 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hsq_lt : (2 * Real.sqrt 8) ^ 2 < (Real.sqrt 13 + Real.sqrt 5) ^ 2 := by nlinarith
  nlinarith

private lemma sombor_shift_core_pos {du dx dz : ℕ} (hdu : 3 ≤ du) (hdx : dx = 1 ∨ dx = 2)
    (hdz : 2 ≤ dz) :
    somborTerm du dx + somborTerm 1 dz - somborTerm 2 dx - somborTerm 2 dz > 0 := by
  have h1 : somborTerm 3 dx ≤ somborTerm du dx := somborTerm_mono hdu le_rfl
  have htheta : theta (dz : ℝ) ≤ theta 2 := by
    rcases eq_or_lt_of_le hdz with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (strictAntiOn_theta (by norm_num) (Nat.cast_nonneg dz) (by exact_mod_cast hlt))
  have htheta_eq : somborTerm 2 dz - somborTerm 1 dz = theta (dz : ℝ) := by
    simp only [somborTerm_def, theta_apply]
    have h4 : (2 : ℝ) ^ 2 + (dz : ℝ) ^ 2 = (dz : ℝ) ^ 2 + 4 := by ring
    have h1' : (1 : ℝ) ^ 2 + (dz : ℝ) ^ 2 = (dz : ℝ) ^ 2 + 1 := by ring
    rw [Nat.cast_ofNat, Nat.cast_one, h4, h1']
  have htheta2 : theta 2 = Real.sqrt 8 - Real.sqrt 5 := by
    simp only [theta_apply]; norm_num
  rcases hdx with rfl | rfl
  · have h31 : somborTerm 3 1 = Real.sqrt 10 := by simp [somborTerm_def]; norm_num
    have h21 : somborTerm 2 1 = Real.sqrt 5 := by simp [somborTerm_def]; norm_num
    have h10_8 : Real.sqrt 8 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · have h32 : somborTerm 3 2 = Real.sqrt 13 := by simp [somborTerm_def]; norm_num
    have h22 : somborTerm 2 2 = Real.sqrt 8 := by simp [somborTerm_def]; norm_num
    have hcore := sqrt13_add_sqrt5_gt_two_sqrt8
    linarith

private lemma moveEdge_degree_of_valid (G : SimpleGraph V) [DecidableRel G.Adj]
    {u x y : V} (hux : G.Adj u x) (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y)
    (huy_ne : u ≠ y) :
    let G' := moveEdge G u x y
    G'.degree u = G.degree u - 1 ∧
    G'.degree y = G.degree y + 1 ∧
    G'.degree x = G.degree x ∧
    ∀ w : V, w ≠ u → w ≠ y → G'.degree w = G.degree w := by
  classical
  intro G'
  have hnb_u : G'.neighborFinset u = (G.neighborFinset u).erase x := by
    ext w
    rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset, moveEdge_adj]
    constructor
    · rintro (⟨hadj, hne⟩ | ⟨heq, _⟩)
      · refine ⟨fun hwx ↦ hne (by simp [hwx]), hadj⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hux.ne rfl).elim
        · exact (huy_ne rfl).elim
    · rintro ⟨hwx, hadj⟩
      left
      refine ⟨hadj, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hwx rfl
      · exact hux.ne rfl
  have hnb_y : G'.neighborFinset y = insert x (G.neighborFinset y) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, mem_neighborFinset, moveEdge_adj]
    constructor
    · rintro (⟨hadj, _⟩ | ⟨heq, _⟩)
      · exact Or.inr hadj
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hyx, rfl⟩ | ⟨_, rfl⟩
        · exact (hxy_ne hyx.symm).elim
        · exact Or.inl rfl
    · rintro (rfl | hadj)
      · exact Or.inr ⟨Sym2.eq_swap, hxy_ne.symm⟩
      · left
        refine ⟨hadj, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hyu, _⟩ | ⟨hyx, _⟩
        · exact huy_ne hyu.symm
        · exact hxy_ne hyx.symm
  have hnb_x : G'.neighborFinset x = insert y ((G.neighborFinset x).erase u) := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, mem_neighborFinset, moveEdge_adj]
    constructor
    · rintro (⟨hadj, hne⟩ | ⟨heq, _⟩)
      · right
        refine ⟨fun hwu ↦ hne (by simp [hwu, Sym2.eq_swap]), hadj⟩
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact (hxy_ne rfl).elim
    · rintro (rfl | ⟨hwu, hadj⟩)
      · exact Or.inr ⟨rfl, hxy_ne⟩
      · left
        refine ⟨hadj, fun heq ↦ ?_⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact hux.ne rfl
        · exact hwu rfl
  have hnb_other : ∀ w : V, w ≠ u → w ≠ x → w ≠ y →
      G'.neighborFinset w = G.neighborFinset w := by
    intro w hwu hwx hwy
    ext t
    rw [mem_neighborFinset, mem_neighborFinset, moveEdge_adj]
    constructor
    · rintro (⟨hadj, _⟩ | ⟨heq, _⟩)
      · exact hadj
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (hwx rfl).elim
        · exact (hwy rfl).elim
    · intro hadj
      left
      refine ⟨hadj, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hwu rfl
      · exact hwx rfl
  have hdu : G'.degree u = G.degree u - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_u,
      Finset.card_erase_of_mem ((G.mem_neighborFinset u x).mpr hux),
      SimpleGraph.card_neighborFinset_eq_degree]
  have hdy : G'.degree y = G.degree y + 1 := by
    have hxnot : x ∉ G.neighborFinset y := by
      rw [mem_neighborFinset]; exact fun h ↦ hxy_nadj h.symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_y, Finset.card_insert_of_notMem hxnot,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hdx : G'.degree x = G.degree x := by
    have hynot : y ∉ (G.neighborFinset x).erase u := by
      rw [Finset.mem_erase, mem_neighborFinset]; exact fun h ↦ hxy_nadj h.2
    have huin : u ∈ G.neighborFinset x := (G.mem_neighborFinset x u).mpr hux.symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_x, Finset.card_insert_of_notMem hynot,
      Finset.card_erase_of_mem huin, SimpleGraph.card_neighborFinset_eq_degree]
    have hpos : 1 ≤ G.degree x := Finset.card_pos.mpr ⟨u, huin⟩
    omega
  refine ⟨hdu, hdy, hdx, fun w hwu hwy ↦ ?_⟩
  by_cases hwx : w = x
  · subst hwx; exact hdx
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_other w hwu hwx hwy,
      SimpleGraph.card_neighborFinset_eq_degree]

/-- **Lemma 2.1 (`lemma31`, `main.tex:134-170`)** in direct local-degree form:
if `u` has degree `≥ 3`, `x ∈ N_G(u)` has degree `1` or `2`, `y` is a pendent vertex
distinct from `u, x` with `¬ G.Adj x y` whose unique neighbor `z` has degree `≥ 2`, then
moving edge `ux` to `xy` strictly decreases the Sombor index. -/
theorem somborIndex_moveEdge_lt_of_degrees (G : SimpleGraph V) [DecidableRel G.Adj]
    {u x y z : V} (hux : G.Adj u x) (hyz : G.Adj y z)
    (hdu : 3 ≤ G.degree u) (hdx : G.degree x = 1 ∨ G.degree x = 2)
    (hdy : G.degree y = 1) (hdz : 2 ≤ G.degree z)
    (hxy_ne : x ≠ y) (hxy_nadj : ¬ G.Adj x y) (huy_ne : u ≠ y) :
    (moveEdge G u x y).somborIndex < G.somborIndex := by
  classical
  let G' := moveEdge G u x y
  obtain ⟨hdu', hdy', hdx', hdother⟩ :=
    moveEdge_degree_of_valid G hux hxy_ne hxy_nadj huy_ne
  have hdy'2 : G'.degree y = 2 := by rw [hdy', hdy]
  have hdz_ne_y : z ≠ y := hyz.ne.symm
  have hnb_y_unique : ∀ w : V, G.Adj y w → w = z := by
    intro w hyw
    have hcard : (G.neighborFinset y).card = 1 := hdy
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hz1 : z ∈ G.neighborFinset y := (G.mem_neighborFinset y z).mpr hyz
    have hw1 : w ∈ G.neighborFinset y := (G.mem_neighborFinset y w).mpr hyw
    rw [ha, Finset.mem_singleton] at hz1 hw1
    exact hw1.trans hz1.symm
  have hux_mem : s(u, x) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hux
  have hxy_nmem : s(x, y) ∉ G.edgeFinset := fun h ↦ hxy_nadj (G.mem_edgeFinset.mp h)
  have hxy_nmem_er : s(x, y) ∉ G.edgeFinset.erase s(u, x) :=
    fun h ↦ hxy_nmem (Finset.mem_of_mem_erase h)
  have hedge_G' : G'.edgeFinset = insert s(x, y) (G.edgeFinset.erase s(u, x)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_insert, Finset.mem_erase, G', moveEdge_adj]
      constructor
      · rintro (⟨hab, hne⟩ | ⟨heq, _⟩)
        · exact Or.inr ⟨hne, hab⟩
        · exact Or.inl heq
      · rintro (heq | ⟨hne, hab⟩)
        · right
          refine ⟨heq, fun hab_eq ↦ ?_⟩
          subst hab_eq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxy_ne rfl
        · exact Or.inl ⟨hab, hne⟩
  rw [somborIndex_eq_sum_edgeFinset G', somborIndex_eq_sum_edgeFinset G, hedge_G',
    Finset.sum_insert hxy_nmem_er]
  have hG_split : ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun a b ↦ somborTerm (G.degree a) (G.degree b),
        fun _ _ ↦ somborTerm_comm _ _⟩ e =
      somborTerm (G.degree u) (G.degree x) +
      ∑ e ∈ G.edgeFinset.erase s(u, x),
        Sym2.lift ⟨fun a b ↦ somborTerm (G.degree a) (G.degree b),
          fun _ _ ↦ somborTerm_comm _ _⟩ e := by
    rw [← Finset.add_sum_erase _ _ hux_mem]; rfl
  rw [hG_split]
  have hyz_mem_er : s(y, z) ∈ G.edgeFinset.erase s(u, x) := by
    rw [Finset.mem_erase, mem_edgeFinset]
    refine ⟨fun heq ↦ ?_, hyz⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact huy_ne rfl
    · exact hxy_ne rfl
  have hS_G' : ∑ e ∈ G.edgeFinset.erase s(u, x),
      Sym2.lift ⟨fun a b ↦ somborTerm (G'.degree a) (G'.degree b),
        fun _ _ ↦ somborTerm_comm _ _⟩ e =
      somborTerm (G'.degree y) (G'.degree z) +
      ∑ e ∈ (G.edgeFinset.erase s(u, x)).erase s(y, z),
        Sym2.lift ⟨fun a b ↦ somborTerm (G'.degree a) (G'.degree b),
          fun _ _ ↦ somborTerm_comm _ _⟩ e := by
    rw [← Finset.add_sum_erase _ _ hyz_mem_er]; rfl
  have hS_G : ∑ e ∈ G.edgeFinset.erase s(u, x),
      Sym2.lift ⟨fun a b ↦ somborTerm (G.degree a) (G.degree b),
        fun _ _ ↦ somborTerm_comm _ _⟩ e =
      somborTerm (G.degree y) (G.degree z) +
      ∑ e ∈ (G.edgeFinset.erase s(u, x)).erase s(y, z),
        Sym2.lift ⟨fun a b ↦ somborTerm (G.degree a) (G.degree b),
          fun _ _ ↦ somborTerm_comm _ _⟩ e := by
    rw [← Finset.add_sum_erase _ _ hyz_mem_er]; rfl
  rw [hS_G', hS_G]
  have hxy_term : Sym2.lift ⟨fun a b ↦ somborTerm (G'.degree a) (G'.degree b),
      fun _ _ ↦ somborTerm_comm _ _⟩ s(x, y) = somborTerm 2 (G.degree x) := by
    change somborTerm (G'.degree x) (G'.degree y) = _
    rw [hdx', hdy'2, somborTerm_comm]
  rw [hxy_term]
  have hrem_le : ∑ e ∈ (G.edgeFinset.erase s(u, x)).erase s(y, z),
        Sym2.lift ⟨fun a b ↦ somborTerm (G'.degree a) (G'.degree b),
          fun _ _ ↦ somborTerm_comm _ _⟩ e ≤
      ∑ e ∈ (G.edgeFinset.erase s(u, x)).erase s(y, z),
        Sym2.lift ⟨fun a b ↦ somborTerm (G.degree a) (G.degree b),
          fun _ _ ↦ somborTerm_comm _ _⟩ e := by
    refine Finset.sum_le_sum fun e he ↦ ?_
    rcases Finset.mem_erase.mp he with ⟨hne_yz, he1⟩
    rcases Finset.mem_erase.mp he1 with ⟨_, heG⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := G.mem_edgeFinset.mp heG
      have ha_ny : a ≠ y := by
        rintro rfl
        have hbz : b = z := hnb_y_unique b hab
        exact hne_yz (by simp [hbz])
      have hb_ny : b ≠ y := by
        rintro rfl
        have haz : a = z := hnb_y_unique a hab.symm
        exact hne_yz (by simp [haz, Sym2.eq_swap])
      have hda : G'.degree a ≤ G.degree a := by
        by_cases hau : a = u
        · subst hau; rw [hdu']; exact Nat.sub_le _ _
        · rw [hdother a hau ha_ny]
      have hdb : G'.degree b ≤ G.degree b := by
        by_cases hbu : b = u
        · subst hbu; rw [hdu']; exact Nat.sub_le _ _
        · rw [hdother b hbu hb_ny]
      exact somborTerm_mono hda hdb
  by_cases hzu : z = u
  · subst hzu
    have h1 : somborTerm 2 (G.degree x) < somborTerm (G.degree z) (G.degree x) :=
      somborTerm_strictMono_left (by omega)
    have h2 : somborTerm (G'.degree y) (G'.degree z) < somborTerm (G.degree y) (G.degree z) := by
      rw [hdy'2, hdu', hdy, somborTerm_def, somborTerm_def]
      apply Real.sqrt_lt_sqrt (by positivity)
      have hz1 : ((G.degree z - 1 : ℕ) : ℝ) = (G.degree z : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      have hz3 : (3 : ℝ) ≤ (G.degree z : ℝ) := by exact_mod_cast hdu
      rw [hz1]
      norm_num
      nlinarith
    linarith
  · have hdz' : G'.degree z = G.degree z := hdother z hzu hdz_ne_y
    rw [hdy'2, hdz', hdy]
    have hcore := sombor_shift_core_pos hdu hdx hdz
    linarith

/-- **Lemma 2.1 (`lemma31`, `main.tex:134-170`)**: Let $P$ and $Q$ be two distinct pendent paths
with origins $u$ and $v$ in $G$, $x$ the neighbor of $u$ on $P$, and $y$ the pendent vertex on $Q$.
Then for $G' = G - ux + xy$, $SO(G') < SO(G)$. -/
theorem somborIndex_moveEdge_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v x y y' : V} {hux : G.Adj u x} {P' : G.Walk x y'} {Q : G.Walk v y}
    (hP : IsPendantPath G (SimpleGraph.Walk.cons hux P'))
    (hQ : IsPendantPath G Q) (hdisj : x ≠ y ∧ ¬ G.Adj x y) :
    (moveEdge G u x y).somborIndex < G.somborIndex := by
  rw [isPendantPath_def] at hP hQ
  have hdu : 3 ≤ G.degree u := hP.2.2.1
  have hdy : G.degree y = 1 := hQ.2.2.2.1
  have huy_ne : u ≠ y := fun h ↦ by subst h; omega
  have hdx : G.degree x = 1 ∨ G.degree x = 2 := by
    by_cases hxy' : x = y'
    · subst hxy'; exact Or.inl hP.2.2.2.1
    · right
      apply hP.2.2.2.2 x
      · exact List.mem_cons_of_mem u (SimpleGraph.Walk.start_mem_support P')
      · exact hux.ne.symm
      · exact hxy'
  have hy_pos : 0 < (G.neighborFinset y).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdy]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hy_pos
  have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hz
  have hdz : 2 ≤ G.degree z := by
    have hQlen := hQ.2.1
    cases hrev : Q.reverse with
    | nil =>
      have : Q.length = 0 := by
        have := congrArg SimpleGraph.Walk.length hrev
        simpa using this
      omega
    | @cons _ w _ hyw q' =>
      have hwz : w = z := by
        have hcard : (G.neighborFinset y).card = 1 := hdy
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
        have hw1 : w ∈ G.neighborFinset y := (G.mem_neighborFinset y w).mpr hyw
        rw [ha, Finset.mem_singleton] at hz hw1
        exact hw1.trans hz.symm
      subst w
      by_cases hzv : z = v
      · subst hzv; have := hQ.2.2.1; omega
      · have hzmem : z ∈ Q.support := by
          have : z ∈ Q.reverse.support := by
            rw [hrev]; exact List.mem_cons_of_mem y (SimpleGraph.Walk.start_mem_support q')
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        have hdeg2 := hQ.2.2.2.2 z hzmem hzv hyz.ne.symm
        omega
  exact somborIndex_moveEdge_lt_of_degrees G hux hyz hdu hdx hdy hdz hdisj.1 hdisj.2 huy_ne

end Lemma21

/-! ### 2. Lemma 3.3 (`lem-8`): Karamata's inequality for strictly convex functions -/

section Karamata

/-- **Lemma 3.3 (`lem-8`, `main.tex:259-263`, Karamata's inequality)**: If `f : ℝ → ℝ` is strictly
convex on `I` and `A, B : Fin m → ℝ` are non-increasing sequences in `I` such that `A` majorizes
`B` (`TauCeti.MajorizedBy B A`), then `∑ i, f (B i) ≤ ∑ i, f (A i)`, with equality if and only if
`A = B`. -/
theorem karamata_strictConvexOn {m : ℕ} {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ I f) {A B : Fin m → ℝ}
    (hA_anti : Antitone A) (hB_anti : Antitone B)
    (hA_mem : ∀ i, A i ∈ I) (hmaj : TauCeti.MajorizedBy B A) :
    ∑ i, f (B i) ≤ ∑ i, f (A i) ∧ (∑ i, f (B i) = ∑ i, f (A i) ↔ A = B) := by
  have hle : ∑ i, f (B i) ≤ ∑ i, f (A i) :=
    hmaj.sum_comp_le_of_convexOn hf.convexOn hA_mem
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hAB ↦ by rw [hAB]⟩⟩
  have hmaj_inc : TauCeti.MajorizedBy (TauCeti.incSort B) (TauCeti.incSort A) := by
    rw [TauCeti.incSort_def, TauCeti.incSort_def]
    exact (hmaj.comp_perm_left _).comp_perm_right _
  obtain ⟨k, u, _, _, hu0, hulast, _, hustep⟩ :=
    TauCeti.exists_monotone_robinHood_chain_of_majorizedBy
      (TauCeti.incSort_monotone B) (TauCeti.incSort_monotone A) hmaj_inc
  have hu_mem : ∀ j : Fin (k + 1), ∀ i : Fin m, u j i ∈ I := fun j ↦ by
    induction j using Fin.induction with
    | zero =>
      intro i
      rw [hu0, TauCeti.incSort_def]
      exact hA_mem _
    | succ j ih =>
      exact (hustep j).majorizedBy.mem_of_convex hf.1 ih
  have hu_le : ∀ j : Fin (k + 1), ∑ i, f (u j i) ≤ ∑ i, f (u 0 i) := fun j ↦ by
    induction j using Fin.induction with
    | zero => exact le_rfl
    | succ j ih =>
      exact ((hustep j).majorizedBy.sum_comp_le_of_convexOn hf.convexOn
        (hu_mem j.castSucc)).trans ih
  have hstep_eq : ∀ j : Fin k, ∑ i, f (u j.succ i) = ∑ i, f (u j.castSucc i) := by
    intro j
    have h1 : ∑ i, f (u j.succ i) ≤ ∑ i, f (u j.castSucc i) :=
      (hustep j).majorizedBy.sum_comp_le_of_convexOn hf.convexOn (hu_mem j.castSucc)
    have htail : ∑ i, f (u (Fin.last k) i) ≤ ∑ i, f (u j.succ i) := by
      have hchain : ∀ r : Fin (k + 1), j.succ ≤ r → ∑ i, f (u r i) ≤ ∑ i, f (u j.succ i) := by
        intro r
        induction r using Fin.induction with
        | zero => intro h; exact absurd h (Fin.not_le.mpr (Fin.succ_pos j))
        | succ r ih =>
          intro hle_r
          rcases eq_or_lt_of_le hle_r with hr_eq | hlt_r
          · rw [← hr_eq]
          · have hle' : j.succ ≤ r.castSucc := Fin.le_castSucc_iff.mpr hlt_r
            exact ((hustep r).majorizedBy.sum_comp_le_of_convexOn hf.convexOn
              (hu_mem r.castSucc)).trans (ih hle')
      exact hchain (Fin.last k) (Fin.le_last _)
    have hhead : ∑ i, f (u j.castSucc i) ≤ ∑ i, f (u 0 i) := hu_le j.castSucc
    have hsum0 : ∑ i, f (u 0 i) = ∑ i, f (A i) := by
      rw [hu0]
      obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_incSort A
      rw [hσ]
      exact Equiv.sum_comp σ (fun i ↦ f (A i))
    have hsumlast : ∑ i, f (u (Fin.last k) i) = ∑ i, f (B i) := by
      rw [hulast]
      obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_incSort B
      rw [hσ]
      exact Equiv.sum_comp σ (fun i ↦ f (B i))
    linarith
  have hu_const : ∀ j : Fin k, u j.succ = u j.castSucc := by
    intro j
    obtain ⟨p, q, t, ht, hupd⟩ := (hustep j).exists_convex_swap
    by_contra hne
    have hpq : p ≠ q := by
      rintro rfl
      apply hne
      rw [hupd]
      ext i; simp only [Equiv.swap_self, Function.comp_apply, Equiv.refl_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    have hval_ne : u j.castSucc p ≠ u j.castSucc q := by
      intro hval
      apply hne
      rw [hupd]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      by_cases hip : i = p
      · subst hip; rw [Equiv.swap_apply_left, hval]; ring
      · by_cases hiq : i = q
        · subst hiq; rw [Equiv.swap_apply_right, hval]; ring
        · rw [Equiv.swap_apply_of_ne_of_ne hip hiq]; ring
    have ht0 : 0 < t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · exfalso
        have hm1 : Monotone (u j.castSucc) := (TauCeti.isMonotoneRobinHoodStep_iff.mp (hustep j)).1
        have hm2 : Monotone (u j.succ) := (TauCeti.isMonotoneRobinHoodStep_iff.mp (hustep j)).2.1
        rcases lt_or_gt_of_ne hpq with hlt | hlt
        · have h1 := hm1 (le_of_lt hlt)
          have h2 := hm2 (le_of_lt hlt)
          rw [hupd] at h2
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, zero_mul,
            sub_zero, one_mul, zero_add, Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
          exact hval_ne (le_antisymm h1 h2)
        · have h1 := hm1 (le_of_lt hlt)
          have h2 := hm2 (le_of_lt hlt)
          rw [hupd] at h2
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, zero_mul,
            sub_zero, one_mul, zero_add, Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
          exact hval_ne (le_antisymm h2 h1)
      · exact hpos
    have ht1 : t < 1 := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exfalso; apply hne; rw [hupd]; ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, sub_self,
          zero_mul, one_mul, add_zero]
      · exact hlt
    have hlt_p : f (t * u j.castSucc p + (1 - t) * u j.castSucc q) <
        t * f (u j.castSucc p) + (1 - t) * f (u j.castSucc q) :=
      hf.2 (hu_mem j.castSucc p) (hu_mem j.castSucc q) hval_ne ht0 (sub_pos.mpr ht1)
        (add_sub_cancel _ _)
    have hlt_q : f (t * u j.castSucc q + (1 - t) * u j.castSucc p) <
        t * f (u j.castSucc q) + (1 - t) * f (u j.castSucc p) :=
      hf.2 (hu_mem j.castSucc q) (hu_mem j.castSucc p) hval_ne.symm ht0 (sub_pos.mpr ht1)
        (add_sub_cancel _ _)
    have hsum_lt : ∑ i, f (u j.succ i) < ∑ i, f (u j.castSucc i) := by
      have h1 : ∑ i, f (u j.succ i) =
          f (u j.succ p) + f (u j.succ q) +
            ∑ i ∈ (Finset.univ.erase p).erase q, f (u j.succ i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        ring
      have h2 : ∑ i, f (u j.castSucc i) =
          f (u j.castSucc p) + f (u j.castSucc q) +
            ∑ i ∈ (Finset.univ.erase p).erase q, f (u j.castSucc i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        ring
      have hrest : ∑ i ∈ (Finset.univ.erase p).erase q, f (u j.succ i) =
          ∑ i ∈ (Finset.univ.erase p).erase q, f (u j.castSucc i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases Finset.mem_erase.mp hi with ⟨hiq, hip⟩
        have hip' : i ≠ p := (Finset.mem_erase.mp hip).1
        rw [hupd]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hip' hiq]
        congr 1; ring
      have hp_eq : u j.succ p = t * u j.castSucc p + (1 - t) * u j.castSucc q := by
        rw [hupd]; simp [Equiv.swap_apply_left]
      have hq_eq : u j.succ q = t * u j.castSucc q + (1 - t) * u j.castSucc p := by
        rw [hupd]; simp [Equiv.swap_apply_right]
      rw [h1, h2, hrest, hp_eq, hq_eq]
      linarith
    linarith [hstep_eq j]
  have hinc_eq : TauCeti.incSort B = TauCeti.incSort A := by
    have hall : ∀ j : Fin (k + 1), u j = u 0 := fun j ↦ by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact (hu_const j).trans ih
    have := hall (Fin.last k)
    rwa [hulast, hu0] at this
  have hdec_eq : TauCeti.decSort B = TauCeti.decSort A := by
    rw [TauCeti.decSort_eq_incSort_rev, TauCeti.decSort_eq_incSort_rev, hinc_eq]
  rw [TauCeti.decSort_eq_self_of_antitone hB_anti,
    TauCeti.decSort_eq_self_of_antitone hA_anti] at hdec_eq
  exact hdec_eq.symm

/-- The function $f(x) = \sqrt{1 + x^2}$ is strictly convex on $[0, +\infty)$
(`main.tex:321, 397`). -/
theorem strictConvexOn_sqrt_one_add_sq :
    StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ Real.sqrt (1 + x ^ 2)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  have hsq1 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hpos1 : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hpos2 : 0 < Real.sqrt (1 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcs : 1 + x * y < Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by
    have hdiff : (1 + x ^ 2) * (1 + y ^ 2) - (1 + x * y) ^ 2 = (x - y) ^ 2 := by ring
    have hsq_pos : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have hxy_nn : 0 ≤ 1 + x * y := by positivity
    have hprod_sq : (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) ^ 2 =
        (1 + x ^ 2) * (1 + y ^ 2) := by nlinarith
    have hprod_pos : 0 < Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by positivity
    nlinarith
  have h_lhs_sq : 1 + (a * x + b * y) ^ 2 <
      (a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2)) ^ 2 := by
    have h1 : (a + b) ^ 2 = 1 := by rw [hab]; norm_num
    have h2 : 1 + (a * x + b * y) ^ 2 =
        a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2) + 2 * a * b * (1 + x * y) := by nlinarith
    have h3 : (a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2)) ^ 2 =
        a ^ 2 * (1 + x ^ 2) + b ^ 2 * (1 + y ^ 2) +
        2 * a * b * (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) := by nlinarith
    have hab_pos : 0 < 2 * a * b := by positivity
    nlinarith
  have hrhs_nn : 0 ≤ a * Real.sqrt (1 + x ^ 2) + b * Real.sqrt (1 + y ^ 2) := by positivity
  rw [← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_lt_sqrt (by positivity) h_lhs_sq

end Karamata

/-! ### 3. Lemma 3.5 (`lemma54`): Analytic inequality for pendent vertex transfer -/

section Lemma35

/-- The auxiliary function $\phi(x) = (x + 1)\sqrt{(x + a)^2 + 1} - x\sqrt{(x + a - 1)^2 + 1}$
from the proof of Lemma 3.5 (`main.tex:345`). -/
noncomputable def phiShift (a x : ℝ) : ℝ :=
  (x + 1) * Real.sqrt ((x + a) ^ 2 + 1) - x * Real.sqrt ((x + a - 1) ^ 2 + 1)

theorem phiShift_def (a x : ℝ) :
    phiShift a x = (x + 1) * Real.sqrt ((x + a) ^ 2 + 1) - x * Real.sqrt ((x + a - 1) ^ 2 + 1) :=
  by rfl

theorem strictMonoOn_phiShift {a : ℝ} (ha : 1 ≤ a) :
    StrictMonoOn (phiShift a) (Set.Ici (0 : ℝ)) := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (phiShift a)
      (Real.sqrt ((x + a) ^ 2 + 1) + (x + 1) * (x + a) / Real.sqrt ((x + a) ^ 2 + 1) -
        (Real.sqrt ((x + a - 1) ^ 2 + 1) +
          x * (x + a - 1) / Real.sqrt ((x + a - 1) ^ 2 + 1))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (t + a) ^ 2 + 1) (2 * (x + a)) x := by
      simpa using ((hasDerivAt_id x).add_const a).pow 2 |>.add_const (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((t + a) ^ 2 + 1))
        ((2 * (x + a)) / (2 * Real.sqrt ((x + a) ^ 2 + 1))) x :=
      h1.sqrt (by positivity)
    have h3 : HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.sqrt ((t + a) ^ 2 + 1))
        (1 * Real.sqrt ((x + a) ^ 2 + 1) +
          (x + 1) * ((2 * (x + a)) / (2 * Real.sqrt ((x + a) ^ 2 + 1)))) x :=
      ((hasDerivAt_id x).add_const (1 : ℝ)).mul h2
    have h4 : HasDerivAt (fun t : ℝ ↦ (t + a - 1) ^ 2 + 1) (2 * (x + a - 1)) x := by
      simpa using (((hasDerivAt_id x).add_const a).sub_const (1 : ℝ)).pow 2 |>.add_const (1 : ℝ)
    have h5 : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((t + a - 1) ^ 2 + 1))
        ((2 * (x + a - 1)) / (2 * Real.sqrt ((x + a - 1) ^ 2 + 1))) x :=
      h4.sqrt (by positivity)
    have h6 : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt ((t + a - 1) ^ 2 + 1))
        (1 * Real.sqrt ((x + a - 1) ^ 2 + 1) +
          x * ((2 * (x + a - 1)) / (2 * Real.sqrt ((x + a - 1) ^ 2 + 1)))) x :=
      (hasDerivAt_id x).mul h5
    have hsub := h3.sub h6
    have hs1 : Real.sqrt ((x + a) ^ 2 + 1) ≠ 0 := by positivity
    have hs2 : Real.sqrt ((x + a - 1) ^ 2 + 1) ≠ 0 := by positivity
    have hfun : phiShift a =
        (fun t ↦ (t + 1) * Real.sqrt ((t + a) ^ 2 + 1)) -
          fun t ↦ t * Real.sqrt ((t + a - 1) ^ 2 + 1) := by
      ext t; rfl
    rw [hfun]
    convert hsub using 1
    field_simp
  have hderiv_pos : ∀ x ∈ Set.Ici (0 : ℝ),
      0 < Real.sqrt ((x + a) ^ 2 + 1) + (x + 1) * (x + a) / Real.sqrt ((x + a) ^ 2 + 1) -
        (Real.sqrt ((x + a - 1) ^ 2 + 1) +
          x * (x + a - 1) / Real.sqrt ((x + a - 1) ^ 2 + 1)) := by
    intro x hx
    have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
    have hu : 0 ≤ x + a - 1 := by linarith
    have hv : x + a - 1 < x + a := by linarith
    have hsq_lt : Real.sqrt ((x + a - 1) ^ 2 + 1) < Real.sqrt ((x + a) ^ 2 + 1) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hfrac_lt : (x + a - 1) / Real.sqrt ((x + a - 1) ^ 2 + 1) <
        (x + a) / Real.sqrt ((x + a) ^ 2 + 1) := by
      have hp1 : 0 < Real.sqrt ((x + a - 1) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      have hp2 : 0 < Real.sqrt ((x + a) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [div_lt_div_iff₀ hp1 hp2]
      have hsq1 : Real.sqrt ((x + a - 1) ^ 2 + 1) ^ 2 = (x + a - 1) ^ 2 + 1 :=
        Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt ((x + a) ^ 2 + 1) ^ 2 = (x + a) ^ 2 + 1 :=
        Real.sq_sqrt (by positivity)
      have hlhs_nn : 0 ≤ (x + a - 1) * Real.sqrt ((x + a) ^ 2 + 1) := by positivity
      have hrhs_pos : 0 < (x + a) * Real.sqrt ((x + a - 1) ^ 2 + 1) := by positivity
      have hsq_ineq : ((x + a - 1) * Real.sqrt ((x + a) ^ 2 + 1)) ^ 2 <
          ((x + a) * Real.sqrt ((x + a - 1) ^ 2 + 1)) ^ 2 := by
        have h1 : ((x + a - 1) * Real.sqrt ((x + a) ^ 2 + 1)) ^ 2 =
            (x + a - 1) ^ 2 * ((x + a) ^ 2 + 1) := by nlinarith
        have h2 : ((x + a) * Real.sqrt ((x + a - 1) ^ 2 + 1)) ^ 2 =
            (x + a) ^ 2 * ((x + a - 1) ^ 2 + 1) := by nlinarith
        nlinarith
      nlinarith
    have hterm_lt : x * ((x + a - 1) / Real.sqrt ((x + a - 1) ^ 2 + 1)) <
        (x + 1) * ((x + a) / Real.sqrt ((x + a) ^ 2 + 1)) := by
      have hf1 : 0 ≤ (x + a - 1) / Real.sqrt ((x + a - 1) ^ 2 + 1) := by positivity
      have hf2 : 0 < (x + a) / Real.sqrt ((x + a) ^ 2 + 1) := by positivity
      nlinarith
    have hre1 : (x + 1) * (x + a) / Real.sqrt ((x + a) ^ 2 + 1) =
        (x + 1) * ((x + a) / Real.sqrt ((x + a) ^ 2 + 1)) := by ring
    have hre2 : x * (x + a - 1) / Real.sqrt ((x + a - 1) ^ 2 + 1) =
        x * ((x + a - 1) / Real.sqrt ((x + a - 1) ^ 2 + 1)) := by ring
    linarith
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ici (0 : ℝ) := interior_subset hx
    rw [(hderiv x hx').deriv]
    exact hderiv_pos x hx'

/-- **Lemma 3.5 (`lemma54`, `main.tex:339-355`)**: If $x \ge y \ge 0$ and $a \ge 1$, then
$$(x + 1)\sqrt{(x + a)^2 + 1} + y\sqrt{(y + a - 1)^2 + 1} \ge
  x\sqrt{(x + a - 1)^2 + 1} + (y + 1)\sqrt{(y + a)^2 + 1}.$$ -/
theorem sombor_pendant_shift_ineq {x y a : ℝ} (hxy : y ≤ x) (hy : 0 ≤ y) (ha : 1 ≤ a) :
    x * Real.sqrt ((x + a - 1) ^ 2 + 1) + (y + 1) * Real.sqrt ((y + a) ^ 2 + 1) ≤
      (x + 1) * Real.sqrt ((x + a) ^ 2 + 1) + y * Real.sqrt ((y + a - 1) ^ 2 + 1) := by
  have h := (strictMonoOn_phiShift ha).monotoneOn (Set.mem_Ici.mpr hy)
    (Set.mem_Ici.mpr (le_trans hy hxy)) hxy
  rw [phiShift_def, phiShift_def] at h
  linarith

/-- Strict version of Lemma 3.5 when `y < x`. -/
theorem sombor_pendant_shift_lt {x y a : ℝ} (hxy : y < x) (hy : 0 ≤ y) (ha : 1 ≤ a) :
    x * Real.sqrt ((x + a - 1) ^ 2 + 1) + (y + 1) * Real.sqrt ((y + a) ^ 2 + 1) <
      (x + 1) * Real.sqrt ((x + a) ^ 2 + 1) + y * Real.sqrt ((y + a - 1) ^ 2 + 1) := by
  have h := strictMonoOn_phiShift ha (Set.mem_Ici.mpr hy)
    (Set.mem_Ici.mpr (le_of_lt (lt_of_le_of_lt hy hxy))) hxy
  rw [phiShift_def, phiShift_def] at h
  linarith

end Lemma35

end Papers.arxiv_2305_04554

end
