module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agelos Georgakopoulos, Alex Wendland, "A
   study of 2-ended graphs via harmonic functions", arXiv:2304.13317,
   https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Agelos Georgakopoulos and Alex Wendland, "A study of 2-ended graphs via harmonic functions",
arXiv:2304.13317 (v1), https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023
Agelos Georgakopoulos and Alex Wendland, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_13317/README.md.
-/

public import Papers.arxiv_2304_13317.HarmonicExistence
public import Papers.arxiv_2304_13317.RecurrentGraphs

/-!
# Dimension Two of Lipschitz Harmonic Functions on Recurrent Graphs Quasi-Isometric to `ℝ`

Formalization under standard Lean axioms of Section 3.3, Section 3.4, and the bounded-degree
variant (`2-ended.tex:76`) from Agelos Georgakopoulos and Alex Wendland, *"A study of 2-ended
graphs via harmonic functions"* (`arXiv:2304.13317v1`, <https://arxiv.org/abs/2304.13317v1>).

## Main declarations

* **Sequential convergence to graph ends and two-ended exhaustions**: `TendstoEnd`,
  `tendstoEnd_subseq`, `eventually_mem_of_tendstoEnd_of_isFiniteCut`,
  `exists_subseq_tendstoEnd_or`.
* **Zero-cut-flow constancy**:
  `eq_const_of_isRecurrent_of_isQuasiIsometric_real_of_cutFlow_ohmDual_eq_zero`.
* **Dimension two of `LipschitzHarmonic G`**:
  `finrank_lipschitzHarmonic_eq_two`, `finrank_lipschitzHarmonic_eq_two_of_bddDegree`,
  `exists_unique_smul_add_const_of_mem_lipschitzHarmonic`.

## Source correspondence

Anchored to `2-ended.tex` (`arXiv:2304.13317v1`):
* `\label{lem const}` (`2-ended.tex:279-308`):
  `eq_const_of_isRecurrent_of_isQuasiIsometric_real_of_cutFlow_ohmDual_eq_zero`.
* `\label{dim Lip}` (`2-ended.tex:71-76, 310-322`): `finrank_lipschitzHarmonic_eq_two`,
  `finrank_lipschitzHarmonic_eq_two_of_bddDegree`,
  `exists_unique_smul_add_const_of_mem_lipschitzHarmonic`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Filter BigOperators SimpleGraph
open scoped Topology

namespace Papers.arxiv_2304_13317

/-! ### 1. Sequential Convergence to Ends and Two-Ended Exhaustions -/

section SequentialEnds

variable {V : Type*}

/-- A sequence of vertices `w : ℕ → V` converges to the graph end `ε : G.GraphEnd` if for every
finite vertex set `K`, `w n` eventually lies in the end component `ε.endComponent hK`. -/
def TendstoEnd {G : SimpleGraph V} (w : ℕ → V) (ε : G.GraphEnd) : Prop :=
  ∀ (K : Set V) (hK : K.Finite), ∀ᶠ n in Filter.atTop, w n ∈ ε.endComponent hK

theorem tendstoEnd_def {G : SimpleGraph V} (w : ℕ → V) (ε : G.GraphEnd) :
    TendstoEnd w ε =
      ∀ (K : Set V) (hK : K.Finite), ∀ᶠ n in Filter.atTop, w n ∈ ε.endComponent hK := rfl

@[simp, grind =]
theorem tendstoEnd_iff {G : SimpleGraph V} {w : ℕ → V} {ε : G.GraphEnd} :
    TendstoEnd w ε ↔
      ∀ (K : Set V) (hK : K.Finite), ∀ᶠ n in Filter.atTop, w n ∈ ε.endComponent hK := Iff.rfl

/-- Any strictly monotone subsequence of a sequence converging to an end `ε` also converges to
`ε`. -/
theorem tendstoEnd_subseq {G : SimpleGraph V} {w : ℕ → V} {ε : G.GraphEnd}
    (hw : TendstoEnd w ε) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoEnd (w ∘ φ) ε := fun K hK ↦ hφ.tendsto_atTop.eventually (hw K hK)

private lemma endComponent_subset_of_subset {G : SimpleGraph V} (ω : G.GraphEnd)
    {K₁ K₂ : Set V} (hK₁ : K₁.Finite) (hK₂ : K₂.Finite) (hsub : K₁ ⊆ K₂) :
    (ω.endComponent hK₂ : Set V) ⊆ (ω.endComponent hK₁ : Set V) := by
  induction ω using GraphEnd.ind with
  | h r =>
    rw [GraphEnd.endComponent_toEnd, GraphEnd.endComponent_toEnd]
    have hhom : (r.endComponent hK₂).hom hsub = r.endComponent hK₁ := by
      rw [ComponentCompl.hom_eq_iff_not_disjoint]
      obtain ⟨N₂, hN₂⟩ := (r.endComponent_eq_iff hK₂).mp rfl
      obtain ⟨N₁, hN₁⟩ := (r.endComponent_eq_iff hK₁).mp rfl
      let N := max N₁ N₂
      exact Set.not_disjoint_iff.mpr
        ⟨r.1 N, hN₂ N (le_max_right _ _), hN₁ N (le_max_left _ _)⟩
    exact hhom ▸ (r.endComponent hK₂).subset_hom hsub

private lemma endComponent_subset_left_of_isFiniteCut {G : SimpleGraph V} {X Y : Set V}
    (hXY : IsFiniteCut G X Y) {ε : G.GraphEnd} (hεX : GraphEnd.LivesIn ε X) :
    let D : Set G.Dart := {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y}
    let hK : ((fun d : G.Dart ↦ d.fst) '' D).Finite :=
      (IsFiniteCut.finite_crossingDarts hXY).image (fun d : G.Dart ↦ d.fst)
    (ε.endComponent hK : Set V) ⊆ X := by
  intro D hK
  have hwalk_same : ∀ {u v : V},
      u ∈ ε.endComponent hK → v ∈ ε.endComponent hK → u ∈ X → v ∈ X := by
    intro u v hu hv huX
    by_contra hvX
    obtain ⟨p, hp⟩ := (ε.endComponent hK).exists_walk_mem hu hv
    obtain ⟨d, hd_mem, hd_fst, hd_snd⟩ := p.exists_boundary_dart X huX hvX
    have hd_in : d ∈ D := ⟨hd_fst, (hXY.mem_right_iff_notMem_left d.snd).mpr hd_snd⟩
    exact (ε.endComponent hK).notMem_of_mem
      (hp d.fst (p.dart_fst_mem_support_of_mem_darts hd_mem))
      (Set.mem_image_of_mem (fun e : G.Dart ↦ e.fst) hd_in)
  obtain ⟨u₀, hu₀⟩ := (ε.endComponent hK).nonempty
  rcases hXY.1.mem_or_mem u₀ with hu₀X | hu₀Y
  · exact fun v hv ↦ hwalk_same hu₀ hv hu₀X
  · exfalso
    have hsubY : (ε.endComponent hK : Set V) ⊆ Y := fun v hv ↦
      (hXY.mem_right_iff_notMem_left v).mpr fun hvX ↦
        hXY.1.notMem_right_of_mem_left (hwalk_same hv hu₀ hvX) hu₀Y
    exact IsFiniteCut.not_livesIn_and_livesIn hXY ε
      ⟨hεX, (GraphEnd.livesIn_endComponent ε hK).mono hsubY⟩

/-- If `w` converges to `ε` and `(X, Y)` is a finite cut with `ε` living in `X`, then `w n ∈ X`
for all sufficiently large `n`. -/
theorem eventually_mem_of_tendstoEnd_of_isFiniteCut {G : SimpleGraph V} {w : ℕ → V}
    {ε : G.GraphEnd} (hw : TendstoEnd w ε) {X Y : Set V}
    (hXY : IsFiniteCut G X Y) (hεX : GraphEnd.LivesIn ε X) :
    ∀ᶠ n in Filter.atTop, w n ∈ X := by
  let D : Set G.Dart := {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y}
  have hK : ((fun d : G.Dart ↦ d.fst) '' D).Finite :=
    (IsFiniteCut.finite_crossingDarts hXY).image (fun d : G.Dart ↦ d.fst)
  exact (hw _ hK).mono fun _ hn ↦ endComponent_subset_left_of_isFiniteCut hXY hεX hn

private lemma exists_ray_of_infinite_componentCompl {G : SimpleGraph V} [G.LocallyFinite]
    {K : Set V} (C : G.ComponentCompl K) (hCinf : (C : Set V).Infinite) :
    ∃ r : G.Ray, ∀ n : ℕ, r.1 n ∈ C := by
  have : Infinite (C : Set V) := hCinf.to_subtype
  have hCconn : C.coeGraph.Connected := by
    rw [connected_iff]
    refine ⟨fun u v ↦ ?_, ⟨⟨C.nonempty.some, C.nonempty.some_mem⟩⟩⟩
    obtain ⟨p, hp⟩ := C.exists_walk_mem u.2 v.2
    have hwalk : ∀ {a b : V} (w : G.Walk a b) (ha : a ∈ C) (hb : b ∈ C),
        (∀ z ∈ w.support, z ∈ C) → C.coeGraph.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b w
      induction w with
      | nil => exact fun _ _ _ ↦ Reachable.rfl
      | @cons a c b hac w' ih =>
        intro ha hb hsup
        have hc : c ∈ C := hsup c (by simp)
        exact (Adj.reachable (G := C.coeGraph) (u := ⟨a, ha⟩) (v := ⟨c, hc⟩) hac).trans
          (ih hc hb fun z hz ↦ hsup z (by simp [hz]))
    exact hwalk p u.2 v.2 hp
  have hCloc : C.coeGraph.LocallyFinite := fun u ↦
    Fintype.ofInjective (fun y : C.coeGraph.neighborSet u ↦
      (⟨y.1.1, y.2⟩ : G.neighborSet u.1))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet u.1 ↦ z.1) h)))
  obtain ⟨r₀, _, hray₀, _⟩ :=
    hCconn.exists_isometric_ray ⟨C.nonempty.some, C.nonempty.some_mem⟩
  exact ⟨⟨fun n ↦ (r₀ n).1, ⟨Subtype.val_injective.comp hray₀.1, fun n ↦ hray₀.2 n⟩⟩,
    fun n ↦ (r₀ n).2⟩

private lemma finite_componentCompl_of_ne_ends {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {ε ζ : G.GraphEnd} (hexh : ∀ ω : G.GraphEnd, ω = ε ∨ ω = ζ)
    {K : Set V} (hK : K.Finite) :
    {x : V | x ∉ K ∧ x ∉ ε.endComponent hK ∧ x ∉ ζ.endComponent hK}.Finite := by
  classical
  have : Fact G.Preconnected := ⟨hconn.preconnected⟩
  have hfin_comp : Finite (G.ComponentCompl (hK.toFinset : Set V)) :=
    G.componentCompl_finite hK.toFinset
  have hK_eq : (hK.toFinset : Set V) = K := hK.coe_toFinset
  have hfin_compK : Finite (G.ComponentCompl K) := hK_eq ▸ hfin_comp
  let _ : Fintype (G.ComponentCompl K) := Fintype.ofFinite (G.ComponentCompl K)
  let bad : Finset (G.ComponentCompl K) :=
    Finset.univ.filter fun C ↦ C ≠ ε.endComponent hK ∧ C ≠ ζ.endComponent hK
  have hbad_fin : ∀ C ∈ bad, (C : Set V).Finite := by
    intro C hC
    obtain ⟨hCε, hCζ⟩ := (Finset.mem_filter.mp hC).2
    by_contra hCinf
    obtain ⟨r, hr⟩ := exists_ray_of_infinite_componentCompl C hCinf
    have hrend : r.toEnd.endComponent hK = C := by
      rw [GraphEnd.endComponent_toEnd, Ray.endComponent_eq_iff]
      exact ⟨0, fun n _ ↦ hr n⟩
    rcases hexh r.toEnd with hε | hζ
    · exact hCε (hrend.symm.trans (congrArg (fun ω : G.GraphEnd ↦ ω.endComponent hK) hε))
    · exact hCζ (hrend.symm.trans (congrArg (fun ω : G.GraphEnd ↦ ω.endComponent hK) hζ))
  have hsub : {x : V | x ∉ K ∧ x ∉ ε.endComponent hK ∧ x ∉ ζ.endComponent hK} ⊆
      ⋃ C ∈ bad, (C : Set V) := by
    intro x ⟨hxK, hxε, hxζ⟩
    let C : G.ComponentCompl K := G.componentComplMk hxK
    have hxC : x ∈ C := G.componentComplMk_mem hxK
    have hCbad : C ∈ bad := Finset.mem_filter.mpr
      ⟨Finset.mem_univ C, fun h ↦ hxε (h ▸ hxC), fun h ↦ hxζ (h ▸ hxC)⟩
    exact Set.mem_biUnion hCbad hxC
  exact (bad.finite_toSet.biUnion hbad_fin).subset hsub

/-- On a connected locally finite two-ended graph `G`, every sequence `v : ℕ → V` whose graph
distance from a basepoint `o` tends to `∞` has a subsequence converging to one of the two ends
`ε` or `ζ`. -/
theorem exists_subseq_tendstoEnd_or {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {ε ζ : G.GraphEnd} (hexh : ∀ ω : G.GraphEnd, ω = ε ∨ ω = ζ)
    (o : V) {v : ℕ → V}
    (hdist : Filter.Tendsto (fun n ↦ G.dist o (v n)) Filter.atTop Filter.atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (TendstoEnd (v ∘ φ) ε ∨ TendstoEnd (v ∘ φ) ζ) := by
  classical
  let B : ℕ → Set V := fun m ↦ {x : V | G.dist o x ≤ m}
  have hB : ∀ m : ℕ, (B m).Finite := fun m ↦ hconn.finite_dist_le o m
  have hF : ∀ m : ℕ,
      (B m ∪ {x : V | x ∉ B m ∧ x ∉ ε.endComponent (hB m) ∧
        x ∉ ζ.endComponent (hB m)}).Finite := fun m ↦
    (hB m).union (finite_componentCompl_of_ne_ends hconn hexh (hB m))
  have hex_step : ∀ (m bound : ℕ), ∃ idx ≥ bound,
      v idx ∈ (ε.endComponent (hB m) : Set V) ∪ (ζ.endComponent (hB m) : Set V) := by
    intro m bound
    let R_m : ℕ := (hF m).toFinset.sup (G.dist o)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdist.eventually_gt_atTop R_m)
    refine ⟨max N bound, le_max_right _ _, ?_⟩
    have hgt : R_m < G.dist o (v (max N bound)) := hN _ (le_max_left _ _)
    have hnotF : v (max N bound) ∉
        B m ∪ {x : V | x ∉ B m ∧ x ∉ ε.endComponent (hB m) ∧
          x ∉ ζ.endComponent (hB m)} := fun hmem ↦ by
      have hle : G.dist o (v (max N bound)) ≤ R_m :=
        Finset.le_sup (f := G.dist o) ((hF m).mem_toFinset.mpr hmem)
      omega
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hnotF
    by_cases hε : v (max N bound) ∈ ε.endComponent (hB m)
    · exact Or.inl hε
    · exact Or.inr (hnotF.2 hnotF.1 hε)
  let φ : ℕ → ℕ := Nat.rec (hex_step 0 0).choose
    fun m prev ↦ (hex_step (m + 1) (prev + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (hex_step (m + 1) (φ m + 1)).choose_spec.1
  have hφ_mem : ∀ m : ℕ,
      v (φ m) ∈ (ε.endComponent (hB m) : Set V) ∪ (ζ.endComponent (hB m) : Set V)
    | 0 => (hex_step 0 0).choose_spec.2
    | m + 1 => (hex_step (m + 1) (φ m + 1)).choose_spec.2
  let Sε : Set ℕ := {m : ℕ | v (φ m) ∈ ε.endComponent (hB m)}
  let Sζ : Set ℕ := {m : ℕ | v (φ m) ∈ ζ.endComponent (hB m)}
  have huniv : Sε ∪ Sζ = Set.univ := by
    ext m; simp only [Sε, Sζ, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hφ_mem m
  have hinf_or : Sε.Infinite ∨ Sζ.Infinite := by
    by_contra hboth; push Not at hboth
    exact Set.infinite_univ (huniv ▸ hboth.1.union hboth.2)
  have build_from_inf : ∀ {ω : G.GraphEnd} {S : Set ℕ},
      S.Infinite → (∀ m ∈ S, v (φ m) ∈ ω.endComponent (hB m)) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoEnd (v ∘ ψ) ω := by
    intro ω S hSinf hSmem
    let ψ₀ : ℕ → ℕ := Nat.nth (· ∈ S)
    have hψ₀_mono : StrictMono ψ₀ := Nat.nth_strictMono hSinf
    have hψ₀_mem : ∀ k : ℕ, ψ₀ k ∈ S := fun k ↦ Nat.nth_mem_of_infinite hSinf k
    refine ⟨φ ∘ ψ₀, hφ_mono.comp hψ₀_mono, fun K hK ↦ ?_⟩
    let R_K : ℕ := hK.toFinset.sup (G.dist o)
    have hKsub : K ⊆ B R_K := fun x hx ↦
      Finset.le_sup (f := G.dist o) (hK.mem_toFinset.mpr hx)
    refine Filter.eventually_atTop.mpr ⟨R_K, fun k hk ↦ ?_⟩
    have hRk_le : R_K ≤ ψ₀ k := hk.trans (hψ₀_mono.id_le k)
    have hBsub : B R_K ⊆ B (ψ₀ k) := fun x hx ↦ le_trans hx hRk_le
    exact endComponent_subset_of_subset ω hK (hB (ψ₀ k)) (hKsub.trans hBsub)
      (hSmem (ψ₀ k) (hψ₀_mem k))
  rcases hinf_or with hεinf | hζinf
  · obtain ⟨ψ, hψ, ht⟩ := build_from_inf hεinf fun _ hm ↦ hm
    exact ⟨ψ, hψ, Or.inl ht⟩
  · obtain ⟨ψ, hψ, ht⟩ := build_from_inf hζinf fun _ hm ↦ hm
    exact ⟨ψ, hψ, Or.inr ht⟩

end SequentialEnds

/-! ### 2. Bounded-Diameter Ball Separators and Zero-Cut-Flow Constancy -/

section ZeroCutFlowConstancy

variable {V : Type*}

private def sepBall (G : SimpleGraph V) (R : ℕ) (v : V) : Set V :=
  {x : V | G.dist v x ≤ R}

private lemma sepBall_finite {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    (R : ℕ) (v : V) : (sepBall G R v).Finite :=
  hconn.finite_dist_le v R

private lemma walk_sign_invariant_of_notMem_sepBall {G : SimpleGraph V} [Fact G.Connected]
    {L C : ℝ} {q : G.WithGraphDist → ℝ} (hL1 : 1 ≤ L)
    (hq : ∀ x y : G.WithGraphDist,
      L⁻¹ * Dist.dist x y - C ≤ Dist.dist (q x) (q y) ∧
        Dist.dist (q x) (q y) ≤ L * Dist.dist x y + C)
    {R : ℕ} (hR : L * (L + 2 * C + 1) ≤ (R : ℝ))
    {v : V} {a b : V} (p : G.Walk a b) (hp : ∀ u ∈ p.support, u ∉ sepBall G R v) :
    (q (.ofVert v) + (L + C) < q (.ofVert a) ∧ q (.ofVert v) + (L + C) < q (.ofVert b)) ∨
      (q (.ofVert a) < q (.ofVert v) - (L + C) ∧ q (.ofVert b) < q (.ofVert v) - (L + C)) := by
  have hLpos : 0 < L := by linarith
  have hfar : ∀ u ∉ sepBall G R v, L + C < |q (.ofVert u) - q (.ofVert v)| := by
    intro u hu
    have hgt : R < G.dist v u := by
      change ¬ G.dist v u ≤ R at hu; omega
    have hlo := (hq (.ofVert v) (.ofVert u)).1
    rw [dist_withGraphDist, SimpleGraph.realDist_def, Real.dist_eq, _root_.abs_sub_comm] at hlo
    have hR1 : ((R + 1 : ℕ) : ℝ) ≤ (G.dist v u : ℝ) := Nat.cast_le.mpr hgt
    push_cast at hR1
    have hdiv : L + 2 * C + 1 < L⁻¹ * (G.dist v u : ℝ) := by
      rw [inv_mul_eq_div, lt_div_iff₀' hLpos]
      linarith [mul_comm L (L + 2 * C + 1)]
    linarith
  induction p with
  | @nil u =>
    rw [Walk.support_nil] at hp
    have hu := hfar u (hp u (List.mem_singleton_self u))
    rcases lt_abs.mp hu with hpos | hneg
    · left; exact ⟨by linarith, by linarith⟩
    · right; exact ⟨by linarith, by linarith⟩
  | @cons x y z hxy q' ih =>
    have hx := hfar x (hp x (Walk.start_mem_support _))
    have hstep := (hq (.ofVert x) (.ofVert y)).2
    rw [dist_withGraphDist, SimpleGraph.realDist_def, dist_eq_one_iff_adj.mpr hxy,
      Nat.cast_one, mul_one, Real.dist_eq] at hstep
    obtain ⟨hyb, hzb⟩ | ⟨hyb, hzb⟩ := ih (fun u hu ↦ hp u (List.mem_cons_of_mem _ hu))
    · left
      have hxy_abs := abs_le.mp hstep
      rcases lt_abs.mp hx with hpos | hneg
      · exact ⟨by linarith, hzb⟩
      · exfalso; linarith [hxy_abs.1]
    · right
      have hxy_abs := abs_le.mp hstep
      rcases lt_abs.mp hx with hpos | hneg
      · exfalso; linarith [hxy_abs.2]
      · exact ⟨by linarith, hzb⟩

private lemma endComponent_sepBall_ne {G : SimpleGraph V} [G.LocallyFinite] [Fact G.Connected]
    (hconn : G.Connected) {ε ζ : G.GraphEnd} (hexh : ∀ ω : G.GraphEnd, ω = ε ∨ ω = ζ)
    {L C : ℝ} {q : G.WithGraphDist → ℝ} (hq : Metric.IsQuasiIsometry L C q)
    {R : ℕ} (hR : L * (L + 2 * C + 1) ≤ (R : ℝ)) (v : V) :
    ε.endComponent (sepBall_finite hconn R v) ≠ ζ.endComponent (sepBall_finite hconn R v) := by
  intro heq
  rw [Metric.isQuasiIsometry_iff, Metric.isQuasiIsometricEmbedding_iff] at hq
  obtain ⟨⟨hL1, hC0, hqi⟩, hsurj⟩ := hq
  have hS := sepBall_finite hconn R v
  let F := sepBall G R v ∪
    {x : V | x ∉ sepBall G R v ∧ x ∉ ε.endComponent hS ∧ x ∉ ζ.endComponent hS}
  have hF : F.Finite := hS.union (finite_componentCompl_of_ne_ends hconn hexh hS)
  let R_F : ℕ := hF.toFinset.sup (G.dist v)
  let M : ℝ := L * (R_F : ℝ) + C + L + 2 * C + 2
  have hLR_nonneg : 0 ≤ L * (R_F : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg R_F)
  obtain ⟨x_pos, hx_pos⟩ := hsurj (q (.ofVert v) + M)
  obtain ⟨x_neg, hx_neg⟩ := hsurj (q (.ofVert v) - M)
  rw [Real.dist_eq] at hx_pos hx_neg
  dsimp only [M] at hx_pos hx_neg
  have hpos_val : q (.ofVert v) + (L + C) < q x_pos := by
    have := (abs_le.mp hx_pos).1; linarith
  have hneg_val : q x_neg < q (.ofVert v) - (L + C) := by
    have := (abs_le.mp hx_neg).2; linarith
  have hpos_far : q (.ofVert v) + (L * (R_F : ℝ) + C) < q x_pos := by
    have := (abs_le.mp hx_pos).1; linarith
  have hneg_far : q x_neg < q (.ofVert v) - (L * (R_F : ℝ) + C) := by
    have := (abs_le.mp hx_neg).2; linarith
  have hnotF_of_far : ∀ u : V, L * (R_F : ℝ) + C < |q (.ofVert u) - q (.ofVert v)| → u ∉ F := by
    intro u hu hmem
    have hd_le : G.dist v u ≤ R_F := Finset.le_sup (f := G.dist v) (hF.mem_toFinset.mpr hmem)
    have hup := (hqi (.ofVert v) (.ofVert u)).2
    rw [dist_withGraphDist, SimpleGraph.realDist_def, Real.dist_eq, _root_.abs_sub_comm] at hup
    have hmul : L * (G.dist v u : ℝ) ≤ L * (R_F : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd_le) (by linarith)
    linarith
  have hxpos_notF : x_pos.toVert ∉ F := hnotF_of_far x_pos.toVert (by
    rw [WithGraphDist.ofVert_toVert, abs_of_pos (by linarith)]; linarith)
  have hxneg_notF : x_neg.toVert ∉ F := hnotF_of_far x_neg.toVert (by
    rw [WithGraphDist.ofVert_toVert, abs_of_neg (by linarith)]; linarith)
  have hxpos_mem : x_pos.toVert ∈ ε.endComponent hS := by
    by_contra hx_not
    exact hxpos_notF (Or.inr ⟨fun h ↦ hxpos_notF (Or.inl h), hx_not, heq ▸ hx_not⟩)
  have hxneg_mem : x_neg.toVert ∈ ε.endComponent hS := by
    by_contra hx_not
    exact hxneg_notF (Or.inr ⟨fun h ↦ hxneg_notF (Or.inl h), hx_not, heq ▸ hx_not⟩)
  obtain ⟨p, hp⟩ := (ε.endComponent hS).exists_walk_mem hxpos_mem hxneg_mem
  rcases walk_sign_invariant_of_notMem_sepBall hL1 hqi hR p
      (fun u hu ↦ (ε.endComponent hS).notMem_of_mem (hp u hu)) with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

private lemma eventually_mem_opp_endComponent_sepBall {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {ε ζ : G.GraphEnd} (hne : ε ≠ ζ) (R : ℕ)
    {v : ℕ → V} (hv : TendstoEnd v ε) (o w₀ : V)
    (hdist : Filter.Tendsto (fun n ↦ G.dist o (v n)) Filter.atTop Filter.atTop) :
    ∀ᶠ n in Filter.atTop, w₀ ∈ ζ.endComponent (sepBall_finite hconn R (v n)) := by
  classical
  obtain ⟨X, Y, hXY, hεX, hζY⟩ := exists_isFiniteCut_livesIn (G := G) hne
  let D : Set G.Dart := {d : G.Dart | d.fst ∈ X ∧ d.snd ∈ Y}
  let K_bd : Set V := (fun d : G.Dart ↦ d.fst) '' D
  have hK_bd : K_bd.Finite := (IsFiniteCut.finite_crossingDarts hXY).image (fun d : G.Dart ↦ d.fst)
  obtain ⟨rζ, rfl⟩ := Quotient.exists_rep ζ
  obtain ⟨N₀, hN₀⟩ := hζY rζ rfl
  let y₀ : V := rζ.1 N₀
  have hy₀Y : y₀ ∈ Y := hN₀ N₀ le_rfl
  obtain ⟨p₀⟩ := hconn.preconnected w₀ y₀
  let K_all : Set V := K_bd ∪ {z : V | z ∈ p₀.support}
  have hK_all : K_all.Finite := hK_bd.union p₀.support.finite_toSet
  let M : ℕ := hK_all.toFinset.sup (G.dist o) + R
  have hvX := eventually_mem_of_tendstoEnd_of_isFiniteCut hv hXY hεX
  have hv_far := hdist.eventually_gt_atTop M
  refine (hvX.and hv_far).mono fun n ⟨hvnX, hvn_far⟩ ↦ ?_
  have hS_disj : Disjoint (sepBall G R (v n)) K_all := by
    rw [Set.disjoint_left]
    intro x hxS hxK
    have hle : G.dist o x ≤ hK_all.toFinset.sup (G.dist o) :=
      Finset.le_sup (f := G.dist o) (hK_all.mem_toFinset.mpr hxK)
    have htri := hconn.dist_triangle (u := o) (v := x) (w := v n)
    rw [SimpleGraph.dist_comm (u := x) (v := v n)] at htri
    change G.dist (v n) x ≤ R at hxS
    omega
  have hS_sub_X : sepBall G R (v n) ⊆ X := by
    intro x hxS
    by_contra hx_notX
    obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist (v n) x
    obtain ⟨d, hd_mem, hd_fst, hd_snd⟩ := q.exists_boundary_dart X hvnX hx_notX
    have hd_in : d ∈ D := ⟨hd_fst, (hXY.mem_right_iff_notMem_left d.snd).mpr hd_snd⟩
    have hfst_in_K : d.fst ∈ K_all :=
      Or.inl (Set.mem_image_of_mem (fun e : G.Dart ↦ e.fst) hd_in)
    have hfst_in_S : d.fst ∈ sepBall G R (v n) := by
      have hsub := length_eq_dist_of_subwalk hq
        (q.isSubwalk_takeUntil (q.dart_fst_mem_support_of_mem_darts hd_mem))
      change G.dist (v n) d.fst ≤ R
      change G.dist (v n) x ≤ R at hxS
      have hfst_sup := q.dart_fst_mem_support_of_mem_darts hd_mem
      obtain ⟨ru, rv, hrq⟩ := q.isSubwalk_takeUntil hfst_sup
      have hlen : (q.takeUntil d.fst hfst_sup).length ≤ q.length := by
        have hlen_eq := congrArg Walk.length hrq
        simp only [Walk.length_append] at hlen_eq
        omega
      omega
    exact Set.disjoint_left.mp hS_disj hfst_in_S hfst_in_K
  let hSn := sepBall_finite hconn R (v n)
  have hrζ_in : ∀ m ≥ N₀, rζ.1 m ∈ (sepBall G R (v n))ᶜ := fun m hm hmem ↦
    hXY.1.notMem_right_of_mem_left (hS_sub_X hmem) (hN₀ m hm)
  have hy₀_mem : y₀ ∈ rζ.toEnd.endComponent hSn := by
    rw [GraphEnd.endComponent_toEnd]
    have hcomp_eq : rζ.endComponent hSn = G.componentComplMk (hrζ_in N₀ le_rfl) := by
      rw [Ray.endComponent_eq_iff]
      refine ⟨N₀, fun m hm ↦ ⟨hrζ_in m hm, ?_⟩⟩
      rw [ConnectedComponent.eq]
      have hreach_ray : ∀ d : ℕ,
          (G.induce (sepBall G R (v n))ᶜ).Reachable
            ⟨rζ.1 N₀, hrζ_in N₀ le_rfl⟩
            ⟨rζ.1 (N₀ + d), hrζ_in (N₀ + d) (Nat.le_add_right _ _)⟩ := by
        intro d
        induction d with
        | zero => exact Reachable.rfl
        | succ d ih =>
          refine ih.trans (Adj.reachable (G := G.induce (sepBall G R (v n))ᶜ) ?_)
          exact rζ.adj (N₀ + d)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact (hreach_ray d).symm
    rw [hcomp_eq]
    exact G.componentComplMk_mem (hrζ_in N₀ le_rfl)
  have hp₀_avoid : ∀ z ∈ p₀.support, z ∉ sepBall G R (v n) := fun z hz hzS ↦
    Set.disjoint_left.mp hS_disj hzS (Or.inr hz)
  have hwalk_comp : ∀ {a b : V} (w : G.Walk a b),
      (∀ z ∈ w.support, z ∉ sepBall G R (v n)) →
      b ∈ rζ.toEnd.endComponent hSn → a ∈ rζ.toEnd.endComponent hSn := by
    intro a b w
    induction w with
    | nil => exact fun _ hb ↦ hb
    | @cons a c b hac w' ih =>
      intro hsup hb
      have hc : c ∈ rζ.toEnd.endComponent hSn :=
        ih (fun z hz ↦ hsup z (List.mem_cons_of_mem _ hz)) hb
      exact ComponentCompl.mem_of_adj c a hc (hsup a (Walk.start_mem_support _)) hac.symm
  exact hwalk_comp p₀ hp₀_avoid hy₀_mem

private lemma finite_inter_endComponents {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) {ε ζ : G.GraphEnd} (hexh : ∀ ω : G.GraphEnd, ω = ε ∨ ω = ζ)
    {K₁ K₂ : Set V} (hK₁ : K₁.Finite) (hK₂ : K₂.Finite)
    (hsep₁ : ε.endComponent hK₁ ≠ ζ.endComponent hK₁)
    (hsep₂ : ε.endComponent hK₂ ≠ ζ.endComponent hK₂) :
    ((ε.endComponent hK₁ : Set V) ∩ (ζ.endComponent hK₂ : Set V)).Finite := by
  classical
  have : Fact G.Preconnected := ⟨hconn.preconnected⟩
  let K := K₁ ∪ K₂
  have hK : K.Finite := hK₁.union hK₂
  have hfin_comp : Finite (G.ComponentCompl (hK.toFinset : Set V)) :=
    G.componentCompl_finite hK.toFinset
  have hK_eq : (hK.toFinset : Set V) = K := hK.coe_toFinset
  have hfin_compK : Finite (G.ComponentCompl K) := hK_eq ▸ hfin_comp
  let _ : Fintype (G.ComponentCompl K) := Fintype.ofFinite (G.ComponentCompl K)
  let U : Set V := (ε.endComponent hK₁ : Set V) ∩ (ζ.endComponent hK₂ : Set V)
  let comps : Finset (G.ComponentCompl K) :=
    Finset.univ.filter fun C ↦ ((C : Set V) ∩ U).Nonempty
  have hcomps_fin : ∀ C ∈ comps, (C : Set V).Finite := by
    intro C hC
    obtain ⟨u, huC, huε₁, huζ₂⟩ := (Finset.mem_filter.mp hC).2
    by_contra hCinf
    obtain ⟨r, hr⟩ := exists_ray_of_infinite_componentCompl C hCinf
    have hrend : r.toEnd.endComponent hK = C := by
      rw [GraphEnd.endComponent_toEnd, Ray.endComponent_eq_iff]
      exact ⟨0, fun n _ ↦ hr n⟩
    rcases hexh r.toEnd with hε | hζ
    · have hsub₂ : (C : Set V) ⊆ (ε.endComponent hK₂ : Set V) :=
        hrend ▸ hε ▸ endComponent_subset_of_subset ε hK₂ hK Set.subset_union_right
      exact Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hsep₂) (hsub₂ huC) huζ₂
    · have hsub₁ : (C : Set V) ⊆ (ζ.endComponent hK₁ : Set V) :=
        hrend ▸ hζ ▸ endComponent_subset_of_subset ζ hK₁ hK Set.subset_union_left
      exact Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint hsep₁) huε₁ (hsub₁ huC)
  have hU_sub : U ⊆ ⋃ C ∈ comps, (C : Set V) := by
    intro u hu
    have huK : u ∉ K := by
      rintro (hu₁ | hu₂)
      · exact (ε.endComponent hK₁).notMem_of_mem hu.1 hu₁
      · exact (ζ.endComponent hK₂).notMem_of_mem hu.2 hu₂
    let C : G.ComponentCompl K := G.componentComplMk huK
    have huC : u ∈ C := G.componentComplMk_mem huK
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ C, ⟨u, huC, hu⟩⟩) huC
  exact (comps.finite_toSet.biUnion hcomps_fin).subset hU_sub

private lemma tendsto_of_tendstoEnd_of_rec {G : SimpleGraph V} [G.LocallyFinite]
    [Fact G.Connected] (hconn : G.Connected) {ε ζ : G.GraphEnd} (hne : ε ≠ ζ)
    (hexh : ∀ ω : G.GraphEnd, ω = ε ∨ ω = ζ)
    (hqi : Metric.IsQuasiIsometric G.WithGraphDist ℝ)
    {h : V → ℝ} (hharm : G.IsHarmonic h) (hlip : G.IsLipschitzFunc h)
    {v : ℕ → V} (hv_end : TendstoEnd v ε)
    (hv_lim : Filter.Tendsto (fun n ↦ h (v n)) Filter.atTop Filter.atTop)
    {w : ℕ → V} (hw_end : TendstoEnd w ε) :
    Filter.Tendsto (fun n ↦ h (w n)) Filter.atTop Filter.atTop := by
  obtain ⟨L, C, q, hqi_emb⟩ := hqi
  obtain ⟨Lh, hLh0, hLh⟩ := hlip
  let R : ℕ := ⌈L * (L + 2 * C + 1)⌉₊
  have hR : L * (L + 2 * C + 1) ≤ (R : ℝ) := Nat.le_ceil _
  let o : V := v 0
  have hv_dist : Filter.Tendsto (fun n ↦ G.dist o (v n)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hv_lim ⊢
    intro B
    obtain ⟨N, hN⟩ := hv_lim (h o + Lh * (B : ℝ) + 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff := abs_sub_le_mul_dist hconn hLh o (v n)
    have hgt := hN n hn
    have hlt : Lh * (B : ℝ) < Lh * (G.dist o (v n) : ℝ) := by
      have := (abs_le.mp hdiff).1; linarith
    have hB_lt : (B : ℝ) < (G.dist o (v n) : ℝ) := by
      by_cases hLh_zero : Lh = 0
      · subst hLh_zero; simp at hlt
      · have hLh_pos : 0 < Lh := lt_of_le_of_ne hLh0 (Ne.symm hLh_zero)
        exact lt_of_mul_lt_mul_left hlt hLh_pos.le
    exact_mod_cast hB_lt.le
  rw [Filter.tendsto_atTop_atTop]
  intro M
  let thresh : ℝ := M + 2 * Lh * (R : ℝ) + 1
  obtain ⟨I, hI⟩ := Filter.eventually_atTop.mp (hv_lim.eventually_ge_atTop thresh)
  let S₁ : Set V := sepBall G R (v I)
  have hS₁ : S₁.Finite := sepBall_finite hconn R (v I)
  have hsep₁ : ε.endComponent hS₁ ≠ ζ.endComponent hS₁ :=
    endComponent_sepBall_ne hconn hexh hqi_emb hR (v I)
  obtain ⟨N_w, hN_w⟩ := Filter.eventually_atTop.mp (hw_end S₁ hS₁)
  have hex_j : ∀ n ≥ N_w, ∃ j ≥ I,
      w n ∈ (ε.endComponent hS₁ : Set V) ∩
        (ζ.endComponent (sepBall_finite hconn R (v j)) : Set V) := by
    intro n hn
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp
      (eventually_mem_opp_endComponent_sepBall hconn hne R hv_end o (w n) hv_dist)
    exact ⟨max I J, le_max_left _ _, hN_w n hn, hJ _ (le_max_right _ _)⟩
  refine ⟨N_w, fun n hn ↦ ?_⟩
  obtain ⟨j, hjI, hwn_mem⟩ := hex_j n hn
  let S₂ : Set V := sepBall G R (v j)
  have hS₂ : S₂.Finite := sepBall_finite hconn R (v j)
  have hsep₂ : ε.endComponent hS₂ ≠ ζ.endComponent hS₂ :=
    endComponent_sepBall_ne hconn hexh hqi_emb hR (v j)
  let U : Set V := (ε.endComponent hS₁ : Set V) ∩ (ζ.endComponent hS₂ : Set V)
  have hU_fin : U.Finite := finite_inter_endComponents hconn hexh hS₁ hS₂ hsep₁ hsep₂
  let K_box : Set V := U ∪ S₁ ∪ S₂
  have hK_box : K_box.Finite := (hU_fin.union hS₁).union hS₂
  have : Finite K_box := hK_box.to_subtype
  let G_box : SimpleGraph K_box := G.induce K_box
  have hloc_box : G_box.LocallyFinite := fun u ↦
    Fintype.ofInjective (fun y : G_box.neighborSet u ↦
      (⟨y.1.1, y.2⟩ : G.neighborSet u.1))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet u.1 ↦ z.1) h)))
  let V' : Set K_box := {x : K_box | x.1 ∈ U}
  have hreach_box : ∀ x : K_box, ∃ b ∉ V', G_box.Reachable x b := by
    intro x
    by_cases hxU : x.1 ∈ U
    · obtain ⟨p, _⟩ := hconn.exists_walk_length_eq_dist x.1 (v I)
      have hwalk_exit : ∀ {u₁ u₂ : V} (q : G.Walk u₁ u₂) (hu₁K : u₁ ∈ K_box), u₂ ∉ U →
          ∃ (b : V) (hbK : b ∈ K_box), b ∉ U ∧ G_box.Reachable ⟨u₁, hu₁K⟩ ⟨b, hbK⟩ := by
        intro u₁ u₂ q
        induction q with
        | nil => intro hu₁K hu₂U; exact ⟨_, hu₁K, hu₂U, Reachable.rfl⟩
        | @cons x₁ d x₂ had q' ih =>
          intro hx₁K hx₂U
          by_cases hx₁U : x₁ ∈ U
          · have hdK : d ∈ K_box := by
              by_cases hdU : d ∈ U
              · exact Or.inl (Or.inl hdU)
              · by_cases hd₁ : d ∈ ε.endComponent hS₁
                · have hd₂ : d ∉ ζ.endComponent hS₂ := fun hd₂ ↦ hdU ⟨hd₁, hd₂⟩
                  have hdS₂ : d ∈ S₂ := by
                    by_contra hd_notS₂
                    exact hd₂ (ComponentCompl.mem_of_adj x₁ d hx₁U.2 hd_notS₂ had)
                  exact Or.inr hdS₂
                · have hdS₁ : d ∈ S₁ := by
                    by_contra hd_notS₁
                    exact hd₁ (ComponentCompl.mem_of_adj x₁ d hx₁U.1 hd_notS₁ had)
                  exact Or.inl (Or.inr hdS₁)
            obtain ⟨b, hbK, hbU, hreach'⟩ := ih hdK hx₂U
            exact ⟨b, hbK, hbU,
              (Adj.reachable (G := G_box) (u := ⟨x₁, hx₁K⟩) (v := ⟨d, hdK⟩) had).trans hreach'⟩
          · exact ⟨x₁, hx₁K, hx₁U, Reachable.rfl⟩
      obtain ⟨b, hbK, hbU, hreach⟩ := hwalk_exit p x.2
        (fun hmem ↦ (ε.endComponent hS₁).notMem_of_mem hmem.1 (by simp [S₁, sepBall]))
      exact ⟨⟨b, hbK⟩, hbU, hreach⟩
    · exact ⟨x, hxU, Reachable.rfl⟩
  have hharm_box : ∀ x ∈ V', IsHarmonicAtVertex G_box (fun z : K_box ↦ h z.1) x := by
    intro x hxU
    rw [isHarmonicAtVertex_iff]
    have hsub_nbr : ∀ y ∈ G.neighborFinset x.1, y ∈ K_box := fun y hy ↦ by
      have had : G.Adj x.1 y := (G.mem_neighborFinset x.1 y).mp hy
      by_cases hyU : y ∈ U
      · exact Or.inl (Or.inl hyU)
      · by_cases hy₁ : y ∈ ε.endComponent hS₁
        · have hy₂ : y ∉ ζ.endComponent hS₂ := fun hy₂ ↦ hyU ⟨hy₁, hy₂⟩
          have hyS₂ : y ∈ S₂ := by
            by_contra hy_notS₂
            exact hy₂ (ComponentCompl.mem_of_adj x.1 y hxU.2 hy_notS₂ had)
          exact Or.inr hyS₂
        · have hyS₁ : y ∈ S₁ := by
            by_contra hy_notS₁
            exact hy₁ (ComponentCompl.mem_of_adj x.1 y hxU.1 hy_notS₁ had)
          exact Or.inl (Or.inr hyS₁)
    have hdeg_eq : G_box.degree x = G.degree x.1 := by
      rw [← G_box.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun z _ ↦ z.1)
        (fun z hz ↦ (G.mem_neighborFinset x.1 z.1).mpr ((G_box.mem_neighborFinset x z).mp hz))
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, hsub_nbr y hy⟩,
          (G_box.mem_neighborFinset x _).mpr ((G.mem_neighborFinset x.1 y).mp hy), rfl⟩)
    have hsum_eq : ∑ z ∈ G_box.neighborFinset x, h z.1 = ∑ y ∈ G.neighborFinset x.1, h y := by
      refine Finset.sum_bij (fun z _ ↦ z.1)
        (fun z hz ↦ (G.mem_neighborFinset x.1 z.1).mpr ((G_box.mem_neighborFinset x z).mp hz))
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ⟨⟨y, hsub_nbr y hy⟩,
          (G_box.mem_neighborFinset x _).mpr ((G.mem_neighborFinset x.1 y).mp hy), rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hdeg_eq, hsum_eq]
    exact hharm x.1
  obtain ⟨⟨b, hb_notV', hble⟩, _⟩ := exists_mem_compl_le_and_ge_of_isHarmonicAtVertex
    hreach_box hharm_box ⟨w n, Or.inl (Or.inl hwn_mem)⟩
  have hb_notU : b.1 ∉ U := hb_notV'
  have hb_in_S : b.1 ∈ S₁ ∪ S₂ := by
    rcases b.2 with (hb | hb) | hb
    · exact absurd hb hb_notU
    · exact Or.inl hb
    · exact Or.inr hb
  have hball_low : ∀ {u : V}, thresh ≤ h u → ∀ y ∈ sepBall G R u, M ≤ h y := by
    intro u hu y hy
    have hdiff := abs_sub_le_mul_dist hconn hLh u y
    have hyR : (G.dist u y : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr hy
    have hmul : Lh * (G.dist u y : ℝ) ≤ Lh * (R : ℝ) :=
      mul_le_mul_of_nonneg_left hyR hLh0
    have hLhR_nonneg : 0 ≤ Lh * (R : ℝ) := mul_nonneg hLh0 (Nat.cast_nonneg R)
    have := (abs_le.mp hdiff).2
    linarith
  have hble' : h b.1 ≤ h (w n) := hble
  rcases hb_in_S with hb₁ | hb₂
  · exact (hball_low (hI I le_rfl) b.1 hb₁).trans hble'
  · exact (hball_low (hI j hjI) b.1 hb₂).trans hble'

/-- **Zero-cut-flow constancy (`\label{lem const}`, `2-ended.tex:279-308`)**: if `G` is connected,
locally finite, recurrent, and quasi-isometric to `ℝ`, `h ∈ LipschitzHarmonic G`, and the Ohm dual
`ohmDual G h` has zero net flow across some finite cut `(X, Y)` separating the two ends of `G`,
then `h` is constant. -/
theorem eq_const_of_isRecurrent_of_isQuasiIsometric_real_of_cutFlow_ohmDual_eq_zero
    {G : SimpleGraph V} [G.LocallyFinite] [Fact G.Connected]
    (hrec : IsRecurrent G) (hqi : Metric.IsQuasiIsometric G.WithGraphDist ℝ)
    {h : V → ℝ} (hh : h ∈ LipschitzHarmonic G)
    {ε₀ ζ₀ : G.GraphEnd} (hne₀ : ε₀ ≠ ζ₀)
    {X Y : Set V} (hXY : IsFiniteCut G X Y)
    (hε₀X : GraphEnd.LivesIn ε₀ X) (hζ₀Y : GraphEnd.LivesIn ζ₀ Y)
    (hcut0 : cutFlow G (ohmDual G h) X Y = 0) (x y : V) :
    h x = h y := by
  classical
  by_contra hnc
  have hconn : G.Connected := Fact.out
  obtain ⟨hharm, hlip⟩ := G.mem_lipschitzHarmonic.mp hh
  obtain ⟨Lh, hLh0, hLh_adj⟩ := hlip
  obtain ⟨ε₁, ζ₁, hne₁, hexh₁⟩ := exists_two_graphEnd_of_isQuasiIsometric_real hqi
  have hunb := unbounded_above_and_below_of_isRecurrent_of_isHarmonic_of_nonconst
    hconn hrec hharm ⟨x, y, hnc⟩
  let u₀ : ℕ → V := fun n ↦ (hunb (n : ℝ)).1.choose
  have hu₀_gt : ∀ n : ℕ, (n : ℝ) < h (u₀ n) := fun n ↦ (hunb (n : ℝ)).1.choose_spec
  let o : V := u₀ 0
  have hu₀_dist : Filter.Tendsto (fun n ↦ G.dist o (u₀ n)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt (h o + Lh * (B : ℝ) + 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdiff := abs_sub_le_mul_dist hconn hLh_adj o (u₀ n)
    have hgt : (N : ℝ) < h (u₀ n) := lt_of_le_of_lt (Nat.cast_le.mpr hn) (hu₀_gt n)
    have hlt : Lh * (B : ℝ) < Lh * (G.dist o (u₀ n) : ℝ) := by
      have := (abs_le.mp hdiff).1; linarith
    have hB_lt : (B : ℝ) < (G.dist o (u₀ n) : ℝ) := by
      by_cases hLh_zero : Lh = 0
      · subst hLh_zero; simp at hlt
      · have hLh_pos : 0 < Lh := lt_of_le_of_ne hLh0 (Ne.symm hLh_zero)
        exact lt_of_mul_lt_mul_left hlt hLh_pos.le
    exact_mod_cast hB_lt.le
  obtain ⟨φ, hφ_mono, hφ_end⟩ := exists_subseq_tendstoEnd_or hconn hexh₁ o hu₀_dist
  have hφ_lim : Filter.Tendsto (fun n ↦ h ((u₀ ∘ φ) n)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_gt M
    exact ⟨N, fun n hn ↦ (le_trans hN.le (Nat.cast_le.mpr (hn.trans (hφ_mono.id_le n)))).trans
      (hu₀_gt (φ n)).le⟩
  have hsym_claim : ∀ {ε ζ : G.GraphEnd} (hne : ε ≠ ζ) (hexh : ∀ ω : G.GraphEnd, ω = ε ∨ ω = ζ)
      {v_up : ℕ → V} (hv_up_end : TendstoEnd v_up ε)
      (hv_up_lim : Filter.Tendsto (fun n ↦ h (v_up n)) Filter.atTop Filter.atTop),
      (∀ {w : ℕ → V}, TendstoEnd w ε →
        Filter.Tendsto (fun n ↦ h (w n)) Filter.atTop Filter.atTop) ∧
      (∀ {w : ℕ → V}, TendstoEnd w ζ →
        Filter.Tendsto (fun n ↦ -h (w n)) Filter.atTop Filter.atTop) := by
    intro ε ζ hne hexh v_up hv_up_end hv_up_lim
    have h_to_pos : ∀ {w : ℕ → V}, TendstoEnd w ε →
        Filter.Tendsto (fun n ↦ h (w n)) Filter.atTop Filter.atTop := fun hw ↦
      tendsto_of_tendstoEnd_of_rec hconn hne hexh hqi hharm (G.mem_lipschitzHarmonic.mp hh).2
        hv_up_end hv_up_lim hw
    refine ⟨h_to_pos, fun {w} hw ↦ ?_⟩
    let z₀ : ℕ → V := fun n ↦ (hunb (n : ℝ)).2.choose
    have hz₀_lt : ∀ n : ℕ, h (z₀ n) < -(n : ℝ) := fun n ↦ (hunb (n : ℝ)).2.choose_spec
    have hz₀_dist : Filter.Tendsto (fun n ↦ G.dist o (z₀ n)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      obtain ⟨N, hN⟩ := exists_nat_gt (-h o + Lh * (B : ℝ) + 1)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hdiff := abs_sub_le_mul_dist hconn hLh_adj o (z₀ n)
      have hlt_n : h (z₀ n) < -(N : ℝ) := lt_of_lt_of_le (hz₀_lt n)
        (neg_le_neg (Nat.cast_le.mpr hn))
      have hlt : Lh * (B : ℝ) < Lh * (G.dist o (z₀ n) : ℝ) := by
        have := (abs_le.mp hdiff).2; linarith
      have hB_lt : (B : ℝ) < (G.dist o (z₀ n) : ℝ) := by
        by_cases hLh_zero : Lh = 0
        · subst hLh_zero; simp at hlt
        · have hLh_pos : 0 < Lh := lt_of_le_of_ne hLh0 (Ne.symm hLh_zero)
          exact lt_of_mul_lt_mul_left hlt hLh_pos.le
      exact_mod_cast hB_lt.le
    obtain ⟨ψ, hψ_mono, hψ_end⟩ := exists_subseq_tendstoEnd_or hconn hexh o hz₀_dist
    have hψ_neg_lim : Filter.Tendsto (fun n ↦ -h ((z₀ ∘ ψ) n)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      obtain ⟨N, hN⟩ := exists_nat_gt M
      refine ⟨N, fun n hn ↦ ?_⟩
      dsimp only [Function.comp_apply]
      have h1 := hz₀_lt (ψ n)
      have h2 : (N : ℝ) ≤ (ψ n : ℝ) := Nat.cast_le.mpr (hn.trans (hψ_mono.id_le n))
      linarith
    have hψ_ζ : TendstoEnd (z₀ ∘ ψ) ζ := by
      rcases hψ_end with hε | hζ
      · exfalso
        have hpos := h_to_pos hε
        obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hpos.eventually_gt_atTop 0)
        obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hψ_neg_lim.eventually_gt_atTop 0)
        linarith [hN₁ (max N₁ N₂) (le_max_left _ _), hN₂ (max N₁ N₂) (le_max_right _ _)]
      · exact hζ
    have hharm_neg : G.IsHarmonic (-h) := by
      simpa using isHarmonic_smul (-1 : ℝ) hharm
    have hlip_neg : G.IsLipschitzFunc (-h) := by
      simpa using isLipschitzFunc_smul (-1 : ℝ) (G.mem_lipschitzHarmonic.mp hh).2
    exact tendsto_of_tendstoEnd_of_rec hconn hne.symm (fun ω ↦ (hexh ω).symm)
      hqi hharm_neg hlip_neg hψ_ζ hψ_neg_lim hw
  obtain ⟨ε, ζ, hne, hexh, h_pos_lim, h_neg_lim⟩ :
      ∃ (ε ζ : G.GraphEnd), ε ≠ ζ ∧ (∀ ω : G.GraphEnd, ω = ε ∨ ω = ζ) ∧
        (∀ {w : ℕ → V}, TendstoEnd w ε →
          Filter.Tendsto (fun n ↦ h (w n)) Filter.atTop Filter.atTop) ∧
        (∀ {w : ℕ → V}, TendstoEnd w ζ →
          Filter.Tendsto (fun n ↦ -h (w n)) Filter.atTop Filter.atTop) := by
    rcases hφ_end with hε | hζ
    · obtain ⟨h1, h2⟩ := hsym_claim hne₁ hexh₁ hε hφ_lim
      exact ⟨ε₁, ζ₁, hne₁, hexh₁, h1, h2⟩
    · obtain ⟨h1, h2⟩ := hsym_claim hne₁.symm (fun ω ↦ (hexh₁ ω).symm) hζ hφ_lim
      exact ⟨ζ₁, ε₁, hne₁.symm, fun ω ↦ (hexh₁ ω).symm, h1, h2⟩
  let P : Set V := {z : V | 0 ≤ h z}
  let N : Set V := {z : V | h z < 0}
  have hPN_cut_base : G.IsCut (G.cutEdgeSet P N) P N :=
    ⟨by
      ext z
      simp only [P, N, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_or_gt 0 (h z),
     Set.disjoint_left.mpr fun z h1 h2 ↦ by
      change 0 ≤ h z at h1
      change h z < 0 at h2
      linarith,
     rfl⟩
  have hPN_fin : (G.cutEdgeSet P N).Finite := by
    by_contra hinf
    have hinf_darts : {d : G.Dart | d.fst ∈ P ∧ d.snd ∈ N}.Infinite := by
      intro hfin
      have hsub_cut : G.cutEdgeSet P N ⊆ (fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) ''
          {d : G.Dart | d.fst ∈ P ∧ d.snd ∈ N} := by
        rintro e ⟨a, haP, b, hbN, heq⟩
        have hadj : G.Adj a b := by
          have he : s(a, b) ∈ G.edgeSet := heq ▸ e.2
          simpa using he
        exact ⟨⟨(a, b), hadj⟩, ⟨haP, hbN⟩, Subtype.ext heq.symm⟩
      exact hinf ((hfin.image fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet)).subset hsub_cut)
    have hinf_verts : {a ∈ P | ∃ b ∈ N, G.Adj a b}.Infinite := by
      intro hfin
      let S_prod : Set (V × V) :=
        ⋃ a ∈ {a ∈ P | ∃ b ∈ N, G.Adj a b}, (fun b ↦ (a, b)) '' G.neighborSet a
      have hS_prod_fin : S_prod.Finite :=
        hfin.biUnion fun a _ ↦ (G.neighborSet a).toFinite.image fun b ↦ (a, b)
      have hsub_darts : {d : G.Dart | d.fst ∈ P ∧ d.snd ∈ N} ⊆
          (fun d : G.Dart ↦ d.toProd) ⁻¹' S_prod := by
        rintro d ⟨hdP, hdN⟩
        exact Set.mem_biUnion (⟨hdP, d.snd, hdN, d.adj⟩ : d.fst ∈ {a ∈ P | ∃ b ∈ N, G.Adj a b})
          (Set.mem_image_of_mem _ d.adj)
      exact hinf_darts ((hS_prod_fin.preimage
        (fun d₁ _ d₂ _ heq ↦ Dart.ext _ _ heq)).subset hsub_darts)
    let emb := hinf_verts.natEmbedding
    let w : ℕ → V := fun n ↦ (emb n).1
    have hw_inj : Function.Injective w := Subtype.val_injective.comp emb.injective
    have hw_mem : ∀ n : ℕ, w n ∈ {a ∈ P | ∃ b ∈ N, G.Adj a b} := fun n ↦ (emb n).2
    have hw_dist : Filter.Tendsto (fun n ↦ G.dist o (w n)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      let K_B := (hconn.finite_dist_le o B).toFinset
      let pre := K_B.preimage w hw_inj.injOn
      refine ⟨pre.sup id + 1, fun n hn ↦ ?_⟩
      have hnot_pre : n ∉ pre := fun hmem ↦ by
        have hle : n ≤ pre.sup id := Finset.le_sup (f := id) hmem
        omega
      have hnot_KB : w n ∉ K_B := fun hmem ↦ hnot_pre (Finset.mem_preimage.mpr hmem)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hnot_KB
      omega
    obtain ⟨ψ, hψ_mono, hψ_end⟩ := exists_subseq_tendstoEnd_or hconn hexh o hw_dist
    have hbd_subseq : ∀ n : ℕ, 0 ≤ h (w (ψ n)) ∧ h (w (ψ n)) ≤ Lh := by
      intro n
      obtain ⟨hwP, b, hbN, hadj⟩ := hw_mem (ψ n)
      have hdiff := abs_sub_le_mul_dist hconn hLh_adj (w (ψ n)) b
      rw [dist_eq_one_iff_adj.mpr hadj, Nat.cast_one, mul_one] at hdiff
      have := (abs_le.mp hdiff).2
      change 0 ≤ h (w (ψ n)) at hwP
      change h b < 0 at hbN
      exact ⟨hwP, by linarith⟩
    rcases hψ_end with hε | hζ
    · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((h_pos_lim hε).eventually_gt_atTop Lh)
      have hM' := hM M le_rfl
      dsimp only [Function.comp_apply] at hM'
      linarith [(hbd_subseq M).2, hM']
    · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((h_neg_lim hζ).eventually_gt_atTop 0)
      have hM' := hM M le_rfl
      dsimp only [Function.comp_apply] at hM'
      linarith [(hbd_subseq M).1, hM']
  have hPN_cut : IsFiniteCut G P N := ⟨hPN_cut_base, hPN_fin⟩
  have hε_in_P : GraphEnd.LivesIn ε P := by
    rcases hPN_cut.livesIn_or_livesIn ε with hP | hN
    · exact hP
    · exfalso
      obtain ⟨r, rfl⟩ := Quotient.exists_rep ε
      obtain ⟨N₀, hN₀⟩ := hN r rfl
      have hr_tend : TendstoEnd r.1 r.toEnd := by
        intro K hK
        obtain ⟨N₁, hN₁⟩ := (r.endComponent_eq_iff hK).mp rfl
        rw [GraphEnd.endComponent_toEnd]
        exact Filter.eventually_atTop.mpr ⟨N₁, hN₁⟩
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((h_pos_lim hr_tend).eventually_gt_atTop 0)
      have hr_neg : h (r.1 (max N₀ M)) < 0 := hN₀ (max N₀ M) (le_max_left _ _)
      have hr_pos : 0 < h (r.1 (max N₀ M)) := hM (max N₀ M) (le_max_right _ _)
      linarith
  have hζ_in_N : GraphEnd.LivesIn ζ N := by
    rcases hPN_cut.livesIn_or_livesIn ζ with hP | hN
    · exfalso
      obtain ⟨r, rfl⟩ := Quotient.exists_rep ζ
      obtain ⟨N₀, hN₀⟩ := hP r rfl
      have hr_tend : TendstoEnd r.1 r.toEnd := by
        intro K hK
        obtain ⟨N₁, hN₁⟩ := (r.endComponent_eq_iff hK).mp rfl
        rw [GraphEnd.endComponent_toEnd]
        exact Filter.eventually_atTop.mpr ⟨N₁, hN₁⟩
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((h_neg_lim hr_tend).eventually_gt_atTop 0)
      have hr_nonneg : 0 ≤ h (r.1 (max N₀ M)) := hN₀ (max N₀ M) (le_max_left _ _)
      have hr_neg : 0 < -h (r.1 (max N₀ M)) := hM (max N₀ M) (le_max_right _ _)
      linarith
    · exact hN
  have hsep_PN : (GraphEnd.LivesIn ε₀ P ∧ GraphEnd.LivesIn ζ₀ N) ∨
      (GraphEnd.LivesIn ε₀ N ∧ GraphEnd.LivesIn ζ₀ P) := by
    rcases hexh ε₀ with rfl | rfl <;> rcases hexh ζ₀ with rfl | rfl
    · exact absurd rfl hne₀
    · exact Or.inl ⟨hε_in_P, hζ_in_N⟩
    · exact Or.inr ⟨hζ_in_N, hε_in_P⟩
    · exact absurd rfl hne₀
  have hends : G.endCount = 2 := endCount_eq_two_of_isQuasiIsometric_real hqi
  have hf_src : IsSourcelessFlow G (ohmDual G h) :=
    (isHarmonic_iff_isSourcelessFlow_ohmDual G h).mp hharm
  have hcut_rel := cutFlow_eq_mul_sign_of_isSourcelessFlow hconn hends hne₀ hf_src
    hXY hPN_cut hε₀X hζ₀Y hsep_PN
  have hcutPN0 : cutFlow G (ohmDual G h) P N = 0 := by
    rw [hcut0] at hcut_rel
    rcases mul_eq_zero.mp hcut_rel.symm with hsign | hval
    · split_ifs at hsign <;> norm_num at hsign
    · exact hval
  obtain ⟨a, ha_gt⟩ := (hunb 1).1
  obtain ⟨b, hb_lt⟩ := (hunb 1).2
  have haP : a ∈ P := show 0 ≤ h a by linarith
  have hbN : b ∈ N := show h b < 0 by linarith
  have hb_notP : b ∉ P := fun hbP ↦ Set.disjoint_left.mp hPN_cut.1.2.1 hbP hbN
  obtain ⟨p⟩ := hconn.preconnected a b
  obtain ⟨d₀, hd₀_mem, hd₀_fst, hd₀_snd⟩ := p.exists_boundary_dart P haP hb_notP
  have hd₀_in : d₀ ∈ {d : G.Dart | d.fst ∈ P ∧ d.snd ∈ N} :=
    ⟨hd₀_fst, (hPN_cut.mem_right_iff_notMem_left d₀.snd).mpr hd₀_snd⟩
  let D_fin := (IsFiniteCut.finite_crossingDarts hPN_cut).toFinset
  have hd₀_D : d₀ ∈ D_fin := (Set.Finite.mem_toFinset _).mpr hd₀_in
  have hpos_sum : 0 < cutFlow G (ohmDual G h) P N := by
    rw [cutFlow_eq_sum (ohmDual G h) (s := D_fin) (fun d hd ↦ (Set.Finite.mem_toFinset _).mpr hd)]
    refine Finset.sum_pos' (fun d hd ↦ ?_) ⟨d₀, hd₀_D, ?_⟩
    · have hd_in := (Set.Finite.mem_toFinset _).mp hd
      rw [ite_eq_left (show d.fst ∈ P ∧ d.snd ∈ N from hd_in)]
      obtain ⟨hdP, hdN⟩ := hd_in
      change 0 ≤ h d.fst at hdP
      change h d.snd < 0 at hdN
      simp only [ohmDual_apply]; linarith
    · rw [ite_eq_left (show d₀.fst ∈ P ∧ d₀.snd ∈ N from hd₀_in)]
      obtain ⟨hdP, hdN⟩ := hd₀_in
      change 0 ≤ h d₀.fst at hdP
      change h d₀.snd < 0 at hdN
      simp only [ohmDual_apply]; linarith
  linarith

end ZeroCutFlowConstancy

/-! ### 3. Dimension Two of `LipschitzHarmonic G` -/

section DimensionTwo

variable {V : Type*}

/-- **Dimension two of `LipschitzHarmonic G` (`\label{dim Lip}`, `2-ended.tex:71-73, 310-322`)**:
if `G` is a connected, locally finite, recurrent graph quasi-isometric to `ℝ`, then the real
vector space `LipschitzHarmonic G` has dimension `2`. -/
theorem finrank_lipschitzHarmonic_eq_two {G : SimpleGraph V} [G.LocallyFinite]
    [Fact G.Connected] (hrec : IsRecurrent G)
    (hqi : Metric.IsQuasiIsometric G.WithGraphDist ℝ) :
    Module.finrank ℝ (LipschitzHarmonic G) = 2 := by
  have hconn : G.Connected := Fact.out
  obtain ⟨o⟩ := hconn.nonempty
  have hends : G.endCount = 2 := endCount_eq_two_of_isQuasiIsometric_real hqi
  obtain ⟨ε, ζ, hne, _⟩ := exists_two_graphEnd_of_isQuasiIsometric_real hqi
  obtain ⟨X, Y, hXY, hεX, hζY⟩ := exists_isFiniteCut_livesIn (G := G) hne
  let Φ : LipschitzHarmonic G →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun h ↦ (h.1 o, cutFlow G (ohmDual G h.1) X Y)
      map_add' := fun h₁ h₂ ↦ by
        ext
        · rfl
        · have heq : ohmDual G (h₁.1 + h₂.1) = ohmDual G h₁.1 + ohmDual G h₂.1 := by
            ext d; simp [ohmDual_apply]; ring
          simp [heq, cutFlow_add hXY]
      map_smul' := fun c h ↦ by
        ext
        · rfl
        · have heq : ohmDual G (c • h.1) = c • ohmDual G h.1 := by
            ext d; simp [ohmDual_apply]; ring
          simp [heq, cutFlow_smul] }
  have hker : LinearMap.ker Φ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    rw [LinearMap.mem_ker, Prod.ext_iff] at hh
    ext x
    have hconst :=
      eq_const_of_isRecurrent_of_isQuasiIsometric_real_of_cutFlow_ohmDual_eq_zero
        hrec hqi h.2 hne hXY hεX hζY hh.2 x o
    exact hconst.trans hh.1
  have hfin_mod : Module.Finite ℝ (LipschitzHarmonic G) :=
    Module.Finite.of_injective Φ (LinearMap.ker_eq_bot.mp hker)
  have hle : Module.finrank ℝ (LipschitzHarmonic G) ≤ 2 := by
    have hfin := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
    simpa using hfin
  have hone_lt : 1 < G.endCount := by rw [hends]; norm_num
  obtain ⟨f₂, hf₂, _, x₀, y₀, hf₂_nc⟩ :=
    exists_nonconst_lipschitzHarmonic_of_one_lt_endCount (G := G) hconn hone_lt
  let f₁ : V → ℝ := fun _ ↦ 1
  have hf₁ : f₁ ∈ LipschitzHarmonic G :=
    G.mem_lipschitzHarmonic.mpr ⟨isHarmonic_const 1, isLipschitzFunc_const 1⟩
  let v₁ : LipschitzHarmonic G := ⟨f₁, hf₁⟩
  let v₂ : LipschitzHarmonic G := ⟨f₂, hf₂⟩
  have hli : LinearIndependent ℝ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hx₀ : c 0 * 1 + c 1 * f₂ x₀ = 0 := by
      have := congr_fun (congr_arg Subtype.val hc) x₀
      simpa [Fin.sum_univ_two, v₁, v₂, f₁] using this
    have hy₀ : c 0 * 1 + c 1 * f₂ y₀ = 0 := by
      have := congr_fun (congr_arg Subtype.val hc) y₀
      simpa [Fin.sum_univ_two, v₁, v₂, f₁] using this
    have hc₁ : c 1 = 0 := by
      have hmul : c 1 * (f₂ x₀ - f₂ y₀) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | hdiff
      · exact h1
      · exact absurd (sub_eq_zero.mp hdiff) hf₂_nc
    fin_cases i
    · rw [hc₁, zero_mul, add_zero, mul_one] at hx₀
      exact hx₀
    · exact hc₁
  have hge : 2 ≤ Module.finrank ℝ (LipschitzHarmonic G) := by
    have hcard := hli.fintype_card_le_finrank
    simpa using hcard
  omega

/-- **Bounded-degree corollary of `\label{dim Lip}` (`2-ended.tex:76`)**: if `G` is a connected
graph of uniformly bounded degree quasi-isometric to `ℝ`, then `LipschitzHarmonic G` has
dimension `2`. -/
theorem finrank_lipschitzHarmonic_eq_two_of_bddDegree {G : SimpleGraph V} [G.LocallyFinite]
    [Fact G.Connected] {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d)
    (hqi : Metric.IsQuasiIsometric G.WithGraphDist ℝ) :
    Module.finrank ℝ (LipschitzHarmonic G) = 2 :=
  finrank_lipschitzHarmonic_eq_two
    (isRecurrent_of_bddDegree_of_isQuasiIsometric_real ⟨d, hdeg⟩ hqi) hqi

/-- **Basis representation in `LipschitzHarmonic G` (`2-ended.tex:74`)**: on a connected, locally
finite, recurrent graph `G` quasi-isometric to `ℝ`, there exists a non-constant
`g ∈ LipschitzHarmonic G` such that every `h ∈ LipschitzHarmonic G` is uniquely of the form
`h = c • g + a` (`h v = c * g v + a`). -/
theorem exists_unique_smul_add_const_of_mem_lipschitzHarmonic {G : SimpleGraph V}
    [G.LocallyFinite] [Fact G.Connected] (hrec : IsRecurrent G)
    (hqi : Metric.IsQuasiIsometric G.WithGraphDist ℝ) :
    ∃ g : V → ℝ, g ∈ LipschitzHarmonic G ∧ (∃ x y : V, g x ≠ g y) ∧
      ∀ h : V → ℝ, h ∈ LipschitzHarmonic G →
        ∃! p : ℝ × ℝ, ∀ v : V, h v = p.1 * g v + p.2 := by
  have hconn : G.Connected := Fact.out
  have hends : G.endCount = 2 := endCount_eq_two_of_isQuasiIsometric_real hqi
  have hone_lt : 1 < G.endCount := by rw [hends]; norm_num
  obtain ⟨g, hg, _, x₀, y₀, hg_nc⟩ :=
    exists_nonconst_lipschitzHarmonic_of_one_lt_endCount (G := G) hconn hone_lt
  obtain ⟨ε, ζ, hne, _⟩ := exists_two_graphEnd_of_isQuasiIsometric_real hqi
  obtain ⟨X, Y, hXY, hεX, hζY⟩ := exists_isFiniteCut_livesIn (G := G) hne
  have hg_cut_ne : cutFlow G (ohmDual G g) X Y ≠ 0 := fun h0 ↦
    hg_nc (eq_const_of_isRecurrent_of_isQuasiIsometric_real_of_cutFlow_ohmDual_eq_zero
      hrec hqi hg hne hXY hεX hζY h0 x₀ y₀)
  refine ⟨g, hg, ⟨x₀, y₀, hg_nc⟩, fun h hh ↦ ?_⟩
  let c : ℝ := cutFlow G (ohmDual G h) X Y / cutFlow G (ohmDual G g) X Y
  let a : ℝ := h x₀ - c * g x₀
  have h_repr : ∀ v : V, h v = c * g v + a := by
    intro v
    let r : V → ℝ := h - (c • g + fun _ ↦ a)
    have hconst_mem : (fun _ : V ↦ a) ∈ LipschitzHarmonic G :=
      G.mem_lipschitzHarmonic.mpr ⟨isHarmonic_const a, isLipschitzFunc_const a⟩
    have hr_mem : r ∈ LipschitzHarmonic G :=
      (LipschitzHarmonic G).sub_mem hh ((LipschitzHarmonic G).add_mem
        ((LipschitzHarmonic G).smul_mem c hg) hconst_mem)
    have hr_ohm : ohmDual G r = ohmDual G h - c • ohmDual G g := by
      ext d; simp [r, ohmDual_apply]; ring
    have hr_cut : cutFlow G (ohmDual G r) X Y = 0 := by
      rw [hr_ohm, cutFlow_sub hXY, cutFlow_smul]
      simp [c, div_mul_cancel₀ _ hg_cut_ne]
    have hr_eq :=
      eq_const_of_isRecurrent_of_isQuasiIsometric_real_of_cutFlow_ohmDual_eq_zero
        hrec hqi hr_mem hne hXY hεX hζY hr_cut v x₀
    have hrx₀ : r x₀ = 0 := by simp [r, a]
    rw [hrx₀] at hr_eq
    have hsub : h v - (c * g v + a) = 0 := by simpa [r] using hr_eq
    linarith
  refine ⟨(c, a), h_repr, fun ⟨c', a'⟩ hp' ↦ ?_⟩
  have hx₀ := hp' x₀
  have hy₀ := hp' y₀
  have hrx₀ := h_repr x₀
  have hry₀ := h_repr y₀
  dsimp only at hx₀ hy₀
  have hc' : c' = c := by
    have hmul : (c' - c) * (g x₀ - g y₀) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | hdiff
    · exact sub_eq_zero.mp h1
    · exact absurd (sub_eq_zero.mp hdiff) hg_nc
  subst hc'
  ext
  · rfl
  · simp only; linarith

end DimensionTwo

end Papers.arxiv_2304_13317

end
