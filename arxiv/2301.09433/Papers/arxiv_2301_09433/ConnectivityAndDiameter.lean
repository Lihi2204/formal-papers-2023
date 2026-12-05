module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randhir Singh, S. C. Patekar, "On the Clean
   Graph of a Ring", arXiv:2301.09433, https://arxiv.org/abs/2301.09433v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09433.Defs

/-!
# Connectivity, Diameter Bound, and Pairwise Distances in $Cl_2(R)$

This module formalizes Theorem 2.1 (, Habibi et al., 2021) on the connectivity and
diameter bound $\mathrm{diam}(Cl_2(R)) \le 3$ of the nonzero clean graph $Cl_2(R)$ by
instantiating `PaperLib.Combinatorics.SimpleGraph.CleanGraph`, and Lemma 3.1 of Randhir Singh
and S. C. Patekar, *On the Clean Graph of a Ring*
(`arXiv:2301.09433`), which classifies all pairwise distances $d((e, u), (f, v))$ in a
connected $Cl_2(R)$.

## Main declarations

- `Papers.arxiv_2301_09433.nonzeroCleanGraph_ediam_le_three_of_nontrivial_idempotent`:
  if $R$ admits a nontrivial idempotent ($e \neq 0, 1$), then $\mathrm{ediam}(Cl_2(R)) \le 3$,
  $\mathrm{diam}(Cl_2(R)) \le 3$, and $Cl_2(R)$ is connected (Theorem 2.1).
- `Papers.arxiv_2301_09433.nonzeroCleanGraph_ediam_le_three_of_connected`,
  `Papers.arxiv_2301_09433.nonzeroCleanGraph_diam_le_three_of_connected`:
  whenever $Cl_2(R)$ is connected, $\mathrm{ediam}(Cl_2(R)) \le 3$ and
  $\mathrm{diam}(Cl_2(R)) \le 3$.
- `Papers.arxiv_2301_09433.nonzeroCleanGraph_not_connected_of_no_nontrivial_idempotent`,
  `Papers.arxiv_2301_09433.nonzeroCleanGraph_connected_iff`: exact characterization of when
  $Cl_2(R)$ is connected (accounting for the one-vertex case when $R$ is nontrivial with only
  trivial idempotents and $U(R) = \{1\}$, such as $\mathbb{Z}_2$).
- `Papers.arxiv_2301_09433.nonzeroCleanGraph_edist_eq_one_iff`,
  `Papers.arxiv_2301_09433.nonzeroCleanGraph_edist_eq_two_of_eq`,
  `Papers.arxiv_2301_09433.nonzeroCleanGraph_edist_eq_two_of_ne`,
  `Papers.arxiv_2301_09433.nonzeroCleanGraph_edist_eq_three`,
  `Papers.arxiv_2301_09433.nonzeroCleanGraph_dist_cases`:
  the four distance cases of Lemma 3.1.

## Source correspondence

- `main.tex`: Theorem 2.1 and Lemma 3.1.

## Formalization Notes

- Theorem 2.1 states that $Cl_2(R)$ is connected iff $R$ has a nontrivial
  idempotent. When $R$ has only trivial idempotents $\{0, 1\}$ ($1 \neq 0$) and $|U(R)| = 1$
  (for example $R = \mathbb{Z}_2$), $V(Cl_2(R)) = \{(1, 1)\}$ has size $1$, so $Cl_2(R)$ is
  connected with extended diameter $0$. When $|U(R)| \ge 2$, having a nontrivial idempotent is
  both necessary and sufficient for connectivity.
- In Lemma 3.1, Case 3 ($ef \neq 0, uv \neq 1, u \neq v, e \neq f$) uses
  $(1 - f, u^{-1})$ as an intermediate vertex; when $f = 1$ (so $e \neq 1$), $(1 - e, v^{-1})$
  serves instead.
-/

public section

namespace Papers.arxiv_2301_09433

section HelperIdempotents

variable {R : Type*} [Ring R]

/-- An idempotent $e \neq 0$ cannot equal $1 - e$. -/
lemma idempotent_ne_one_sub {e : R} (he : IsIdempotentElem e) (hne : e ≠ 0) : e ≠ 1 - e := by
  intro h
  have hmul : e * e = e * (1 - e) := congrArg (e * ·) h
  rw [he.eq, he.mul_one_sub_self] at hmul
  exact hne hmul

/-- Complement of a non-unit nonzero idempotent in $Id(R)^*$. -/
@[expose] def NonzeroIdempotent.complOfNeOne (e : NonzeroIdempotent R) (he1 : e.1 ≠ 1) :
    NonzeroIdempotent R :=
  ⟨1 - e.1, e.2.1.one_sub, sub_ne_zero.mpr he1.symm⟩

@[simp]
lemma NonzeroIdempotent.coe_complOfNeOne (e : NonzeroIdempotent R) (he1 : e.1 ≠ 1) :
    (e.complOfNeOne he1).1 = 1 - e.1 :=
  rfl

lemma NonzeroIdempotent.mul_complOfNeOne (e : NonzeroIdempotent R) (he1 : e.1 ≠ 1) :
    e.1 * (e.complOfNeOne he1).1 = 0 :=
  e.2.1.mul_one_sub_self

lemma NonzeroIdempotent.complOfNeOne_mul (e : NonzeroIdempotent R) (he1 : e.1 ≠ 1) :
    (e.complOfNeOne he1).1 * e.1 = 0 :=
  e.2.1.one_sub_mul_self

end HelperIdempotents

section ConnectivityAndDiameterBound

variable {R : Type*} [Ring R]

/-- **Theorem 2.1 (, forward direction)**: if a ring $R$ possesses a nontrivial
idempotent $e \notin \{0, 1\}$, then $\mathrm{ediam}(Cl_2(R)) \le 3$,
$\mathrm{diam}(Cl_2(R)) \le 3$, and $Cl_2(R)$ is connected. -/
theorem nonzeroCleanGraph_ediam_le_three_of_nontrivial_idempotent
    (he : ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) :
    (nonzeroCleanGraph R).ediam ≤ 3 ∧
      (nonzeroCleanGraph R).diam ≤ 3 ∧
      (nonzeroCleanGraph R).Connected := by
  have hconn := SimpleGraph.connected_cleanGraphTwo_of_exists_nontrivial_idempotent he
  exact ⟨SimpleGraph.ediam_cleanGraphTwo_le_three_of_exists_nontrivial_idempotent he,
    SimpleGraph.diam_cleanGraphTwo_le_three_of_connected R hconn, hconn⟩

/-- **Theorem 2.1 (, extended diameter bound)**: whenever $Cl_2(R)$ is connected,
$\mathrm{ediam}(Cl_2(R)) \le 3$. -/
theorem nonzeroCleanGraph_ediam_le_three_of_connected
    (hconn : (nonzeroCleanGraph R).Connected) :
    (nonzeroCleanGraph R).ediam ≤ 3 :=
  SimpleGraph.ediam_cleanGraphTwo_le_three_of_connected R hconn

/-- **Theorem 2.1 (, diameter bound)**: whenever $Cl_2(R)$ is connected,
$\mathrm{diam}(Cl_2(R)) \le 3$. -/
theorem nonzeroCleanGraph_diam_le_three_of_connected
    (hconn : (nonzeroCleanGraph R).Connected) :
    (nonzeroCleanGraph R).diam ≤ 3 :=
  SimpleGraph.diam_cleanGraphTwo_le_three_of_connected R hconn

/-- When $R$ has only trivial idempotents $\{0, 1\}$ and at least two units, $(1, 1)$ is isolated
in $Cl_2(R)$, so $Cl_2(R)$ is disconnected and $\mathrm{ediam}(Cl_2(R)) = \top$. -/
theorem nonzeroCleanGraph_not_connected_of_no_nontrivial_idempotent
    (hno : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    [Nontrivial R] [Nontrivial Rˣ] :
    ¬ (nonzeroCleanGraph R).Connected ∧ (nonzeroCleanGraph R).ediam = ⊤ := by
  have hnot_conn : ¬ (nonzeroCleanGraph R).Connected :=
    SimpleGraph.not_connected_cleanGraphTwo_of_forall_idempotent_eq_zero_or_one hno
  have _ : Nonempty (NonzeroIdempotent R × Rˣ) :=
    ⟨(⟨1, IsIdempotentElem.one, one_ne_zero⟩, 1)⟩
  exact ⟨hnot_conn, SimpleGraph.ediam_eq_top_of_not_connected hnot_conn⟩

/-- Exact characterization of when $Cl_2(R)$ is connected. -/
theorem nonzeroCleanGraph_connected_iff :
    (nonzeroCleanGraph R).Connected ↔
      (∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) ∨
        (Nontrivial R ∧ (∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) ∧ Subsingleton Rˣ) := by
  constructor
  · intro hconn
    obtain ⟨⟨e, _⟩⟩ := hconn.nonempty
    have hnt : Nontrivial R := ⟨⟨e.1, 0, e.2.2⟩⟩
    rcases (SimpleGraph.connected_cleanGraphTwo_iff R).mp hconn with he | hsub
    · exact Or.inl he
    · by_cases he : ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1
      · exact Or.inl he
      · right
        push Not at he
        refine ⟨hnt, fun g hg ↦ ?_, hsub⟩
        by_cases hg0 : g = 0
        · exact Or.inl hg0
        · exact Or.inr (he g hg hg0)
  · rintro (he | ⟨hnt, _, hsub⟩)
    · exact SimpleGraph.connected_cleanGraphTwo_of_exists_nontrivial_idempotent he
    · exact (SimpleGraph.connected_cleanGraphTwo_iff R).mpr (Or.inr hsub)

end ConnectivityAndDiameterBound

section PairwiseDistances

variable {C : Type*} [CommRing C]

private lemma enat_add_one_le_of_lt {n : ℕ} {x : ℕ∞} (h : (n : ℕ∞) < x) :
    ((n + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with
  | top => exact le_top
  | coe m => exact Nat.cast_le.mpr (Nat.add_one_le_of_lt (Nat.cast_lt.mp h))

/-- **Lemma 3.1 (, Case 1)**: for distinct vertices $x = (e, u)$ and $y = (f, v)$
of $Cl_2(C)$ ($C$ commutative), $d(x, y) = 1$ iff $ef = 0$ or $uv = 1$. -/
theorem nonzeroCleanGraph_edist_eq_one_iff {x y : NonzeroIdempotent C × Cˣ} (hxy : x ≠ y) :
    (nonzeroCleanGraph C).edist x y = 1 ↔ x.1.1 * y.1.1 = 0 ∨ x.2 * y.2 = 1 := by
  rw [SimpleGraph.edist_eq_one_iff_adj, nonzeroCleanGraph_adj_comm]
  exact and_iff_right hxy

/-- Lower bound $2 \le \mathrm{edist}(x, y)$ when $x \neq y$ and $x \nsim y$. -/
lemma two_le_nonzeroCleanGraph_edist {x y : NonzeroIdempotent C × Cˣ}
    (hxy : x ≠ y) (hef : x.1.1 * y.1.1 ≠ 0) (huv : x.2 * y.2 ≠ 1) :
    2 ≤ (nonzeroCleanGraph C).edist x y := by
  have hnot_adj : ¬ (nonzeroCleanGraph C).Adj x y := by
    rw [nonzeroCleanGraph_adj_comm]
    push Not
    exact fun _ ↦ ⟨hef, huv⟩
  have hne0 : (nonzeroCleanGraph C).edist x y ≠ 0 := by
    rw [ne_eq, SimpleGraph.edist_eq_zero_iff]
    exact hxy
  have hne1 : (nonzeroCleanGraph C).edist x y ≠ 1 := by
    rw [ne_eq, SimpleGraph.edist_eq_one_iff_adj]
    exact hnot_adj
  have hpos : (1 : ℕ∞) ≤ (nonzeroCleanGraph C).edist x y :=
    Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
  have hlt : (1 : ℕ∞) < (nonzeroCleanGraph C).edist x y := lt_of_le_of_ne hpos (Ne.symm hne1)
  exact enat_add_one_le_of_lt (n := 1) hlt

/-- **Lemma 3.1 (, Case 2)**: for distinct vertices $(e, u)$ and $(e, v)$ with
$e \neq 1$, $u \neq v$, and $uv \neq 1$, $d((e, u), (e, v)) = 2$. -/
theorem nonzeroCleanGraph_edist_eq_two_of_eq {e : NonzeroIdempotent C} {u v : Cˣ}
    (he1 : e.1 ≠ 1) (huv_ne : u ≠ v) (huv : u * v ≠ 1) :
    (nonzeroCleanGraph C).edist (e, u) (e, v) = 2 := by
  have hxy : ((e, u) : NonzeroIdempotent C × Cˣ) ≠ (e, v) :=
    fun h ↦ huv_ne (congrArg Prod.snd h)
  have hef : e.1 * e.1 ≠ 0 := by
    rw [e.2.1.eq]
    exact e.2.2
  have hlower : 2 ≤ (nonzeroCleanGraph C).edist (e, u) (e, v) :=
    two_le_nonzeroCleanGraph_edist hxy hef huv
  let z : NonzeroIdempotent C × Cˣ := (e.complOfNeOne he1, u)
  have hne_comp : e ≠ e.complOfNeOne he1 :=
    fun h ↦ idempotent_ne_one_sub e.2.1 e.2.2 (congrArg Subtype.val h)
  have hxz : (nonzeroCleanGraph C).Adj (e, u) z :=
    ⟨fun h ↦ hne_comp (congrArg Prod.fst h),
      Or.inl ⟨e.mul_complOfNeOne he1, e.complOfNeOne_mul he1⟩⟩
  have hzy : (nonzeroCleanGraph C).Adj z (e, v) :=
    ⟨fun h ↦ hne_comp (congrArg Prod.fst h).symm,
      Or.inl ⟨e.complOfNeOne_mul he1, e.mul_complOfNeOne he1⟩⟩
  have hupper : (nonzeroCleanGraph C).edist (e, u) (e, v) ≤ 2 := by
    calc
      (nonzeroCleanGraph C).edist (e, u) (e, v)
          ≤ (nonzeroCleanGraph C).edist (e, u) z + (nonzeroCleanGraph C).edist z (e, v) :=
            SimpleGraph.edist_triangle
      _ = 1 + 1 := by
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxz, SimpleGraph.edist_eq_one_iff_adj.mpr hzy]
      _ = 2 := by norm_num
  exact le_antisymm hupper hlower

/-- **Lemma 3.1 (, Case 3)**: for distinct vertices $(e, u)$ and $(f, v)$ with
$e \neq f$, $ef \neq 0$, and $uv \neq 1$, $d((e, u), (f, v)) = 2$. -/
theorem nonzeroCleanGraph_edist_eq_two_of_ne {e f : NonzeroIdempotent C} {u v : Cˣ}
    (hef_ne : e ≠ f) (hef : e.1 * f.1 ≠ 0) (huv : u * v ≠ 1) :
    (nonzeroCleanGraph C).edist (e, u) (f, v) = 2 := by
  have hxy : ((e, u) : NonzeroIdempotent C × Cˣ) ≠ (f, v) :=
    fun h ↦ hef_ne (congrArg Prod.fst h)
  have hlower : 2 ≤ (nonzeroCleanGraph C).edist (e, u) (f, v) :=
    two_le_nonzeroCleanGraph_edist hxy hef huv
  have hupper : (nonzeroCleanGraph C).edist (e, u) (f, v) ≤ 2 := by
    by_cases hf1 : f.1 ≠ 1
    · let z : NonzeroIdempotent C × Cˣ := (f.complOfNeOne hf1, u⁻¹)
      have hne_xz : ((e, u) : NonzeroIdempotent C × Cˣ) ≠ z := by
        intro h
        have heq : e.1 = 1 - f.1 := congrArg (fun p ↦ p.1.1) h
        apply hef
        rw [heq]
        exact f.2.1.one_sub_mul_self
      have hne_zy : z ≠ (f, v) := by
        intro h
        exact idempotent_ne_one_sub f.2.1 f.2.2 (congrArg (fun p ↦ p.1.1) h).symm
      have hxz : (nonzeroCleanGraph C).Adj (e, u) z :=
        ⟨hne_xz, Or.inr (mul_inv_cancel u)⟩
      have hzy : (nonzeroCleanGraph C).Adj z (f, v) :=
        ⟨hne_zy, Or.inl ⟨f.complOfNeOne_mul hf1, f.mul_complOfNeOne hf1⟩⟩
      calc
        (nonzeroCleanGraph C).edist (e, u) (f, v)
            ≤ (nonzeroCleanGraph C).edist (e, u) z + (nonzeroCleanGraph C).edist z (f, v) :=
              SimpleGraph.edist_triangle
        _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxz, SimpleGraph.edist_eq_one_iff_adj.mpr hzy]
        _ = 2 := by norm_num
    · push Not at hf1
      have he1 : e.1 ≠ 1 := fun h ↦ hef_ne (Subtype.ext (h.trans hf1.symm))
      let z : NonzeroIdempotent C × Cˣ := (e.complOfNeOne he1, v⁻¹)
      have hne_xz : ((e, u) : NonzeroIdempotent C × Cˣ) ≠ z := by
        intro h
        exact idempotent_ne_one_sub e.2.1 e.2.2 (congrArg (fun p ↦ p.1.1) h)
      have hne_zy : z ≠ (f, v) := by
        intro h
        have heq : 1 - e.1 = f.1 := congrArg (fun p ↦ p.1.1) h
        apply hef
        rw [← heq]
        exact e.2.1.mul_one_sub_self
      have hxz : (nonzeroCleanGraph C).Adj (e, u) z :=
        ⟨hne_xz, Or.inl ⟨e.mul_complOfNeOne he1, e.complOfNeOne_mul he1⟩⟩
      have hzy : (nonzeroCleanGraph C).Adj z (f, v) :=
        ⟨hne_zy, Or.inr (inv_mul_cancel v)⟩
      calc
        (nonzeroCleanGraph C).edist (e, u) (f, v)
            ≤ (nonzeroCleanGraph C).edist (e, u) z + (nonzeroCleanGraph C).edist z (f, v) :=
              SimpleGraph.edist_triangle
        _ = 1 + 1 := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hxz, SimpleGraph.edist_eq_one_iff_adj.mpr hzy]
        _ = 2 := by norm_num
  exact le_antisymm hupper hlower

/-- **Lemma 3.1 (, Case 4)**: when $Cl_2(C)$ is connected and $(1, u), (1, v)$
satisfy $u \neq v$ and $uv \neq 1$, $d((1, u), (1, v)) = 3$. -/
theorem nonzeroCleanGraph_edist_eq_three (hconn : (nonzeroCleanGraph C).Connected)
    {e f : NonzeroIdempotent C} {u v : Cˣ}
    (he1 : e.1 = 1) (hf1 : f.1 = 1) (huv_ne : u ≠ v) (huv : u * v ≠ 1) :
    (nonzeroCleanGraph C).edist (e, u) (f, v) = 3 := by
  have hef_eq : e = f := Subtype.ext (he1.trans hf1.symm)
  subst hef_eq
  have hxy : ((e, u) : NonzeroIdempotent C × Cˣ) ≠ (e, v) :=
    fun h ↦ huv_ne (congrArg Prod.snd h)
  have hef : e.1 * e.1 ≠ 0 := by
    rw [he1, mul_one]
    exact he1 ▸ e.2.2
  have hlower : 2 ≤ (nonzeroCleanGraph C).edist (e, u) (e, v) :=
    two_le_nonzeroCleanGraph_edist hxy hef huv
  have hne2 : (nonzeroCleanGraph C).edist (e, u) (e, v) ≠ 2 := by
    intro hd2
    have h2 : (nonzeroCleanGraph C).edist (e, u) (e, v) = (2 : ℕ) := hd2
    obtain ⟨w, hlen⟩ := SimpleGraph.exists_walk_of_edist_eq_coe h2
    cases w with
    | nil => exact absurd hlen (by simp)
    | @cons _ z _ hxz w' =>
      cases w' with
      | nil => exact absurd hlen (by simp)
      | @cons _ y' _ hzy w'' =>
        cases w'' with
        | cons _ _ => exact absurd hlen (by simp)
        | nil =>
          rcases (nonzeroCleanGraph_adj_comm.mp hxz).2 with h0 | huw
          · rw [he1, one_mul] at h0
            exact z.1.2.2 h0
          · rcases (nonzeroCleanGraph_adj_comm.mp hzy).2 with h0' | hwv
            · rw [he1, mul_one] at h0'
              exact z.1.2.2 h0'
            · have h1 : z.2 = u⁻¹ := eq_inv_of_mul_eq_one_right huw
              have h2' : z.2 = v⁻¹ := eq_inv_of_mul_eq_one_left hwv
              exact huv_ne (inv_injective (h1.symm.trans h2'))
  have hupper : (nonzeroCleanGraph C).edist (e, u) (e, v) ≤ 3 :=
    le_trans SimpleGraph.edist_le_ediam (nonzeroCleanGraph_ediam_le_three_of_connected hconn)
  have hge3 : 3 ≤ (nonzeroCleanGraph C).edist (e, u) (e, v) := by
    have hgt2 : (2 : ℕ∞) < (nonzeroCleanGraph C).edist (e, u) (e, v) :=
      lt_of_le_of_ne hlower (Ne.symm hne2)
    exact enat_add_one_le_of_lt (n := 2) hgt2
  exact le_antisymm hupper hge3

/-- Combined natural-number distance formula (**Lemma 3.1**) for any
distinct vertices $x = (e, u)$ and $y = (f, v)$ in a connected $Cl_2(C)$. -/
theorem nonzeroCleanGraph_dist_cases [DecidableEq C] (hconn : (nonzeroCleanGraph C).Connected)
    {x y : NonzeroIdempotent C × Cˣ} (hxy : x ≠ y) :
    (nonzeroCleanGraph C).dist x y =
      if x.1.1 * y.1.1 = 0 ∨ x.2 * y.2 = 1 then 1
      else if x.1.1 = 1 ∧ y.1.1 = 1 then 3
      else 2 := by
  have hed : (nonzeroCleanGraph C).edist x y =
      ↑(if x.1.1 * y.1.1 = 0 ∨ x.2 * y.2 = 1 then 1
        else if x.1.1 = 1 ∧ y.1.1 = 1 then 3
        else 2) := by
    by_cases h1 : x.1.1 * y.1.1 = 0 ∨ x.2 * y.2 = 1
    · simp only [h1, ↓reduceIte]
      exact (nonzeroCleanGraph_edist_eq_one_iff hxy).mpr h1
    · push Not at h1
      simp only [show ¬ (x.1.1 * y.1.1 = 0 ∨ x.2 * y.2 = 1) by tauto, ↓reduceIte]
      by_cases h11 : x.1.1 = 1 ∧ y.1.1 = 1
      · simp only [h11, and_self, ↓reduceIte]
        exact nonzeroCleanGraph_edist_eq_three hconn h11.1 h11.2
          (fun h ↦ hxy (Prod.ext (Subtype.ext (h11.1.trans h11.2.symm)) h)) h1.2
      · simp only [h11, ↓reduceIte]
        by_cases hef_eq : x.1 = y.1
        · have hx1 : x.1.1 ≠ 1 := fun hx1 ↦ h11 ⟨hx1, hef_eq ▸ hx1⟩
          have huv_ne : x.2 ≠ y.2 := fun h ↦ hxy (Prod.ext hef_eq h)
          have hgoal := nonzeroCleanGraph_edist_eq_two_of_eq (e := x.1) (u := x.2) (v := y.2)
            hx1 huv_ne h1.2
          have hx_eq : (x.1, x.2) = x := rfl
          have hy_eq : (x.1, y.2) = y := Prod.ext hef_eq rfl
          simpa [hx_eq, hy_eq] using hgoal
        · have hgoal := nonzeroCleanGraph_edist_eq_two_of_ne (e := x.1) (f := y.1)
            (u := x.2) (v := y.2) hef_eq h1.1 h1.2
          exact hgoal
  rw [SimpleGraph.dist, hed]
  simp

end PairwiseDistances

end Papers.arxiv_2301_09433
