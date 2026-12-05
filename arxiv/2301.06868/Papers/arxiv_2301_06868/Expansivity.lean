module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, "Expansivity and periodicity
   in algebraic subshifts", arXiv:2301.06868 (v1), https://arxiv.org/abs/2301.06868v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06868.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Expansivity, Directional Determinism, Corner Periodizers, and Boyle–Lind Finiteness

Formalization of Section 4 (`\label{sec:expansivity}`, lines 447–580) of Jarkko Kari,
*Expansivity and periodicity in algebraic subshifts* (`arXiv:2301.06868v1`).

## Main declarations

- `Papers.arxiv_2301_06868.isCompact_of_isClosed_of_hasFiniteAlphabet`,
  `Papers.arxiv_2301_06868.exists_finset_window_of_det_at_zero`,
  `Papers.arxiv_2301_06868.isDeterministicInDir_iff_eq_at_zero`,
  `Papers.arxiv_2301_06868.exists_slab_radius_of_isExpansiveSubspace`: compactness of closed
  finite-alphabet configuration sets, finite-window determinism at $\vec{0}$, boundary-at-zero
  characterization of directional determinism, and bounded-slab determinism for expansive
  subspaces.
- `Papers.arxiv_2301_06868.isDeterministicInDir_of_periodizer_corner`: Lemma 2, directional
  determinism from a periodizer with a corner at $\vec{0}$.
- `Papers.arxiv_2301_06868.isStronglyPeriodic_of_finite_invariant`,
  `Papers.arxiv_2301_06868.finite_of_isDeterministicInEveryDir`: Theorem 2
  (`\label{thm:boylelind}`, Boyle–Lind), finiteness and strong periodicity of subshifts
  deterministic in every non-zero direction.
- `Papers.arxiv_2301_06868.isDeterministicInDir_of_prod_diffBinomialC_mem_periodizer`,
  `Papers.arxiv_2301_06868.isExpansiveSubspace_of_prod_diffBinomialC_mem_annihilator`: Lemma 3,
  expansivity of $S = \langle \vec{u} \rangle^\perp$ from a product of
  difference binomials in the annihilator.

## Source correspondence

- Source file: `DLT_arXiv.tex` (`arXiv:2301.06868v1`)
- Section 4 (`\label{sec:expansivity}`, lines 473–579): boundary-at-zero determinism (lines
  473–474), Lemma 2 (`\label{lem:corner}`, lines 488–503), bounded-distance slab determinism for
  expansive subspaces (lines 510–517), Theorem 2 (`\label{thm:boylelind}`, lines 520–523), and
  Lemma 3 (`\label{lem:lemx}`, lines 559–579).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06868

open Finset Function Ideal Set Topology
open scoped BigOperators InnerProductSpace

variable {d : ℕ}

/-! ### Inner product and norm lemmas for `gridToEuclidean` -/

@[simp] lemma inner_gridToEuclidean_stdBasisInt_left (i : Fin d)
    (u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (gridToEuclidean (stdBasisInt d i)) u = u i := by
  rw [PiLp.inner_apply]
  simp [stdBasisInt_apply]

@[simp] lemma inner_gridToEuclidean_stdBasisInt_right (u : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    inner ℝ u (gridToEuclidean (stdBasisInt d i)) = u i := by
  rw [real_inner_comm, inner_gridToEuclidean_stdBasisInt_left]

lemma norm_sq_gridToEuclidean_eq_sum_natAbs_sq (x : Grid d) :
    ‖gridToEuclidean x‖ ^ 2 = ((∑ i : Fin d, (x i).natAbs ^ 2 : ℕ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gridToEuclidean_apply, Real.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast, Nat.cast_pow]

/-! ### Propagation of agreement along a direction from a finite window -/

private lemma eq_of_agree_on_discreteHalfSpace_of_window {u : EuclideanSpace ℝ (Fin d)}
    {W : Finset (Grid d)} (hW : ∀ z ∈ W, z ∈ discreteHalfSpace u)
    {c c' : IntConfig d} (hagree : ∀ x ∈ discreteHalfSpace u, c x = c' x)
    (hstep : ∀ y : Grid d, (∀ z ∈ W, c (y + z) = c' (y + z)) → c y = c' y) :
    c = c' := by
  by_cases hW_ne : W.Nonempty
  · let δ : ℝ := -(W.sup' hW_ne (fun z ↦ inner ℝ (gridToEuclidean z) u))
    have hsup_neg : W.sup' hW_ne (fun z ↦ inner ℝ (gridToEuclidean z) u) < 0 :=
      (Finset.sup'_lt_iff hW_ne).mpr fun z hz ↦ hW z hz
    have hδ_pos : 0 < δ := neg_pos.mpr hsup_neg
    have hW_le : ∀ z ∈ W, inner ℝ (gridToEuclidean z) u ≤ -δ := by
      intro z hz
      dsimp [δ]
      rw [neg_neg]
      exact Finset.le_sup' (fun w ↦ inner ℝ (gridToEuclidean w) u) hz
    have hind : ∀ (n : ℕ) (y : Grid d),
        inner ℝ (gridToEuclidean y) u < (n : ℝ) * δ → c y = c' y := by
      intro n
      induction n with
      | zero =>
        intro y hy
        rw [Nat.cast_zero, zero_mul] at hy
        exact hagree y hy
      | succ n ih =>
        intro y hy
        refine hstep y fun z hz ↦ ih (y + z) ?_
        rw [gridToEuclidean_add, inner_add_left]
        have hz_le := hW_le z hz
        push_cast at hy
        linarith
    ext y
    obtain ⟨n, hn⟩ := exists_nat_gt (inner ℝ (gridToEuclidean y) u / δ)
    exact hind n y ((div_lt_iff₀ hδ_pos).mp hn)
  · rw [Finset.not_nonempty_iff_eq_empty] at hW_ne
    ext y
    exact hstep y fun z hz ↦ by simp [hW_ne] at hz

/-! ### Compactness and boundary-at-zero determinism characterization -/

/-- A closed set of integer configurations $X \subseteq \mathbb{Z}^{\mathbb{Z}^d}$ with a finite
alphabet is compact in the product topology. -/
theorem isCompact_of_isClosed_of_hasFiniteAlphabet {X : Set (IntConfig d)}
    (hclosed : IsClosed X) (hfin : HasFiniteAlphabet X) :
    IsCompact X :=
  (isCompact_univ_pi fun _ : Grid d ↦ hfin.isCompact).of_isClosed_subset hclosed
    fun _ hc u _ ↦ Set.mem_biUnion hc (Set.mem_range_self u)

/-- For a compact set of configurations $X$, if agreement on $H_{\vec{u}}$ determines the value at
$\vec{0}$, then there exists a finite window $W \subseteq H_{\vec{u}}$ such that agreement on $W$
already determines the value at $\vec{0}$. -/
theorem exists_finset_window_of_det_at_zero {X : Set (IntConfig d)} (hK : IsCompact X)
    {u : EuclideanSpace ℝ (Fin d)}
    (h0 : ∀ ⦃c c' : IntConfig d⦄, c ∈ X → c' ∈ X →
      (∀ x ∈ discreteHalfSpace u, c x = c' x) → c 0 = c' 0) :
    ∃ W : Finset (Grid d), (↑W : Set (Grid d)) ⊆ discreteHalfSpace u ∧
      ∀ ⦃c c' : IntConfig d⦄, c ∈ X → c' ∈ X → (∀ x ∈ W, c x = c' x) → c 0 = c' 0 := by
  let U : Grid d → Set (IntConfig d × IntConfig d) := fun x ↦ {p | p.1 x ≠ p.2 x}
  have hU_open : ∀ x : Grid d, IsOpen (U x) := fun x ↦
    isOpen_ne_fun ((continuous_apply x).comp continuous_fst)
      ((continuous_apply x).comp continuous_snd)
  have hU0_closed : IsClosed (U 0) := by
    have hcont : Continuous (fun p : IntConfig d × IntConfig d ↦ (p.1 0, p.2 0)) :=
      ((continuous_apply 0).comp continuous_fst).prodMk
        ((continuous_apply 0).comp continuous_snd)
    exact (isClosed_discrete {q : ℤ × ℤ | q.1 ≠ q.2}).preimage hcont
  let K : Set (IntConfig d × IntConfig d) := (X ×ˢ X) ∩ U 0
  have hK_comp : IsCompact K := (hK.prod hK).inter_right hU0_closed
  have hcover : K ⊆ ⋃ x ∈ discreteHalfSpace u, U x := by
    rintro ⟨c, c'⟩ ⟨⟨hc, hc'⟩, hne⟩
    simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hne ⊢
    by_contra! hall
    exact hne (h0 hc hc' hall)
  obtain ⟨W_set, hW_sub, hW_fin, hW_cov⟩ :=
    hK_comp.elim_finite_subcover_image (fun x _ ↦ hU_open x) hcover
  refine ⟨hW_fin.toFinset, by simpa using hW_sub, fun c c' hc hc' hagree ↦ ?_⟩
  by_contra hne
  have hmem : (c, c') ∈ ⋃ x ∈ W_set, U x := hW_cov ⟨⟨hc, hc'⟩, hne⟩
  rcases Set.mem_iUnion₂.mp hmem with ⟨x, hxW, hx_ne⟩
  exact hx_ne (hagree x (hW_fin.mem_toFinset.mpr hxW))

/-- For a closed, translation-invariant set of integer configurations $X$ with a finite alphabet,
determinism in direction $\vec{u}$ is equivalent to uniquely determining the value $c_{\vec{0}}$
from $c \restriction_{H_{\vec{u}}}$. -/
theorem isDeterministicInDir_iff_eq_at_zero {X : Set (IntConfig d)} (hclosed : IsClosed X)
    (hshift : ∀ t : Grid d, MapsTo (translate t) X X) (hfin : HasFiniteAlphabet X)
    (u : EuclideanSpace ℝ (Fin d)) :
    IsDeterministicInDir X u ↔
      ∀ ⦃c c' : IntConfig d⦄, c ∈ X → c' ∈ X →
        (∀ x ∈ discreteHalfSpace u, c x = c' x) → c 0 = c' 0 := by
  refine ⟨fun h c c' hc hc' hagree ↦ congrFun (h hc hc' hagree) 0, fun h0 ↦ ?_⟩
  obtain ⟨W, hW_sub, hW_det⟩ :=
    exists_finset_window_of_det_at_zero
      (isCompact_of_isClosed_of_hasFiniteAlphabet hclosed hfin) h0
  intro c c' hc hc' hagree
  refine eq_of_agree_on_discreteHalfSpace_of_window (fun z hz ↦ hW_sub hz) hagree fun y hy ↦ ?_
  have h0y := hW_det (hshift y hc) (hshift y hc') fun z hz ↦ by
    simpa [translate_apply, add_comm] using hy z hz
  simpa [translate_apply] using h0y

/-- If $S$ is an expansive subspace for a closed, translation-invariant, finite-alphabet set of
integer configurations $X$, then there exists $\delta > 0$ such that agreement on the
$\delta$-neighborhood of $S$ in $\mathbb{Z}^d$ uniquely determines every configuration in $X$. -/
theorem exists_slab_radius_of_isExpansiveSubspace {X : Set (IntConfig d)} (hclosed : IsClosed X)
    (hshift : ∀ t : Grid d, MapsTo (translate t) X X) (hfin : HasFiniteAlphabet X)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hexp : IsExpansiveSubspace X S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃c c' : IntConfig d⦄, c ∈ X → c' ∈ X →
      (∀ v : Grid d, (∃ s ∈ S, ‖gridToEuclidean v - s‖ < δ) → c v = c' v) → c = c' := by
  rcases hexp with ⟨u, hu, rfl, hdet_pos, hdet_neg⟩
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hK : IsCompact X := isCompact_of_isClosed_of_hasFiniteAlphabet hclosed hfin
  obtain ⟨W, hW_sub, hW_det⟩ := exists_finset_window_of_det_at_zero hK
    (fun c c' hc hc' h ↦ congrFun (hdet_pos hc hc' h) 0)
  let R : ℝ := 1 + ∑ z ∈ W, |inner ℝ (gridToEuclidean z) u|
  have hR_pos : 0 < R := by positivity
  have hW_gt : ∀ z ∈ W, -R < inner ℝ (gridToEuclidean z) u := by
    intro z hz
    have hle : |inner ℝ (gridToEuclidean z) u| ≤ ∑ w ∈ W, |inner ℝ (gridToEuclidean w) u| :=
      Finset.single_le_sum (f := fun w ↦ |inner ℝ (gridToEuclidean w) u|)
        (fun w _ ↦ abs_nonneg _) hz
    have hneg : -|inner ℝ (gridToEuclidean z) u| ≤ inner ℝ (gridToEuclidean z) u :=
      neg_abs_le _
    dsimp [R]
    linarith
  refine ⟨R / ‖u‖, div_pos hR_pos hu_norm, fun c c' hc hc' hslab ↦ ?_⟩
  have hslab' : ∀ v : Grid d, |inner ℝ (gridToEuclidean v) u| < R → c v = c' v := by
    intro v hv
    apply hslab v
    let α : ℝ := inner ℝ u (gridToEuclidean v) / ‖u‖ ^ 2
    refine ⟨gridToEuclidean v - α • u, ?_, ?_⟩
    · rw [mem_orthogonalHyperplane_iff, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hu_norm.ne'), sub_self]
    · rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div, abs_sq, sq,
        div_mul_eq_div_div, div_mul_cancel₀ _ hu_norm.ne', real_inner_comm]
      exact (div_lt_div_iff_of_pos_right hu_norm).mpr hv
  have hstep : ∀ y : Grid d, (∀ z ∈ W, c (y + z) = c' (y + z)) → c y = c' y := by
    intro y hy
    have h0y := hW_det (hshift y hc) (hshift y hc') fun z hz ↦ by
      simpa [translate_apply, add_comm] using hy z hz
    simpa [translate_apply] using h0y
  have hpos_half : ∀ y : Grid d, -R < inner ℝ (gridToEuclidean y) u → c y = c' y := by
    by_cases hW_ne : W.Nonempty
    · let δ₁ : ℝ := -(W.sup' hW_ne (fun z ↦ inner ℝ (gridToEuclidean z) u))
      have hsup_neg : W.sup' hW_ne (fun z ↦ inner ℝ (gridToEuclidean z) u) < 0 :=
        (Finset.sup'_lt_iff hW_ne).mpr fun z hz ↦ hW_sub hz
      have hδ₁_pos : 0 < δ₁ := neg_pos.mpr hsup_neg
      have hW_le : ∀ z ∈ W, inner ℝ (gridToEuclidean z) u ≤ -δ₁ := by
        intro z hz; dsimp [δ₁]; rw [neg_neg]
        exact Finset.le_sup' (fun w ↦ inner ℝ (gridToEuclidean w) u) hz
      have hind : ∀ (n : ℕ) (y : Grid d), -R < inner ℝ (gridToEuclidean y) u →
          inner ℝ (gridToEuclidean y) u < R + (n : ℝ) * δ₁ → c y = c' y := by
        intro n
        induction n with
        | zero =>
          intro y hy_low hy_high
          rw [Nat.cast_zero, zero_mul, add_zero] at hy_high
          exact hslab' y (abs_lt.mpr ⟨hy_low, hy_high⟩)
        | succ n ih =>
          intro y hy_low hy_high
          by_cases hyR : inner ℝ (gridToEuclidean y) u < R
          · exact hslab' y (abs_lt.mpr ⟨hy_low, hyR⟩)
          · have hyR' : R ≤ inner ℝ (gridToEuclidean y) u := not_lt.mp hyR
            refine hstep y fun z hz ↦ ih (y + z) ?_ ?_
            · rw [gridToEuclidean_add, inner_add_left]
              have := hW_gt z hz
              linarith
            · rw [gridToEuclidean_add, inner_add_left]
              have := hW_le z hz
              push_cast at hy_high
              linarith
      intro y hy_low
      obtain ⟨n, hn⟩ := exists_nat_gt ((inner ℝ (gridToEuclidean y) u - R) / δ₁)
      have hy_high : inner ℝ (gridToEuclidean y) u < R + (n : ℝ) * δ₁ := by
        have := (div_lt_iff₀ hδ₁_pos).mp hn
        linarith
      exact hind n y hy_low hy_high
    · rw [Finset.not_nonempty_iff_eq_empty] at hW_ne
      intro y _
      exact hstep y fun z hz ↦ by simp [hW_ne] at hz
  refine hdet_neg hc hc' fun y hy ↦ hpos_half y ?_
  rw [mem_discreteHalfSpace_iff, inner_neg_right, neg_lt_zero] at hy
  linarith

/-! ### Lemma 2: Corner periodizer implies directional determinism -/

/-- If a set of integer configurations $X$ admits a periodizer $f \in \mathrm{Per}(X)$ with
$\vec{0} \in \mathrm{Supp}(f)$ and $-\mathrm{Supp}(f) \setminus \{\vec{0}\} \subseteq H_{\vec{u}}$
for a non-zero vector $\vec{u} \in \mathbb{R}^d$, then $X$ is deterministic in direction
$\vec{u}$. -/
theorem isDeterministicInDir_of_periodizer_corner {X : Set (IntConfig d)} {f : LaurentPolyC d}
    (hf : f ∈ subshiftPeriodizerIdeal X) (h0 : (0 : Grid d) ∈ polySupport f)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (hsupp : ∀ v ∈ polySupport f, v ≠ 0 → -v ∈ discreteHalfSpace u) :
    IsDeterministicInDir X u := by
  have hsupp_pos : ∀ v ∈ polySupport f, v ≠ 0 → 0 < inner ℝ (gridToEuclidean v) u := by
    intro v hv hne
    have h := hsupp v hv hne
    rwa [mem_discreteHalfSpace_iff, gridToEuclidean_neg, inner_neg_left, neg_lt_zero] at h
  have hsupp_nonneg : ∀ v ∈ polySupport f, 0 ≤ inner ℝ (gridToEuclidean v) u := by
    intro v hv
    by_cases hne : v = 0
    · subst hne; simp
    · exact (hsupp_pos v hv hne).le
  intro c c' hc hc' hagree
  rw [mem_subshiftPeriodizerIdeal_iff] at hf
  obtain ⟨k₁, hk₁_pos, hper₁⟩ := exists_coord_period_of_isStronglyPeriodic (hf c hc)
  obtain ⟨k₂, hk₂_pos, hper₂⟩ := exists_coord_period_of_isStronglyPeriodic (hf c' hc')
  let k : ℕ := k₁ * k₂
  have hk_pos : 0 < k := Nat.mul_pos hk₁_pos hk₂_pos
  have hper_c : ∀ i : Fin d, IsPeriodicWith (convolveC f c) ((k : ℤ) • stdBasisInt d i) := by
    intro i
    have hmul : ((k : ℤ) • stdBasisInt d i) = (k₂ : ℤ) • ((k₁ : ℤ) • stdBasisInt d i) := by
      dsimp [k]; rw [← mul_smul, mul_comm]
    rw [hmul]; exact (hper₁ i).zsmul (k₂ : ℤ)
  have hper_c' : ∀ i : Fin d, IsPeriodicWith (convolveC f c') ((k : ℤ) • stdBasisInt d i) := by
    intro i
    have hmul : ((k : ℤ) • stdBasisInt d i) = (k₁ : ℤ) • ((k₂ : ℤ) • stdBasisInt d i) := by
      dsimp [k]; rw [← mul_smul]
    rw [hmul]; exact (hper₂ i).zsmul (k₁ : ℤ)
  have hex_i : ∃ i : Fin d, u i ≠ 0 := by
    by_contra! hall
    exact hu (PiLp.ext hall)
  rcases hex_i with ⟨i, hui⟩
  let t : Grid d := if 0 < u i then (k : ℤ) • stdBasisInt d i else -((k : ℤ) • stdBasisInt d i)
  have ht_per_c : IsPeriodicWith (convolveC f c) t := by
    dsimp [t]
    split_ifs
    · exact hper_c i
    · exact (hper_c i).neg
  have ht_per_c' : IsPeriodicWith (convolveC f c') t := by
    dsimp [t]
    split_ifs
    · exact hper_c' i
    · exact (hper_c' i).neg
  have ht_pos : 0 < inner ℝ (gridToEuclidean t) u := by
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    dsimp [t]
    split_ifs with hpos
    · rw [gridToEuclidean_zsmul, inner_smul_left, inner_gridToEuclidean_stdBasisInt_left]
      simpa using mul_pos hkR hpos
    · rw [gridToEuclidean_neg, gridToEuclidean_zsmul, inner_neg_left, inner_smul_left,
        inner_gridToEuclidean_stdBasisInt_left]
      have hneg : u i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hui
      have : (k : ℝ) * u i < 0 := mul_neg_of_pos_of_neg hkR hneg
      simpa using neg_pos.mpr this
  let g : LaurentPolyC d := f * diffBinomialC d t
  have hg_c : convolveC g c = 0 :=
    mem_annihilatorIdeal_iff.mp (mul_diffBinomialC_mem_annihilatorIdeal_of_isPeriodicWith ht_per_c)
  have hg_c' : convolveC g c' = 0 :=
    mem_annihilatorIdeal_iff.mp
      (mul_diffBinomialC_mem_annihilatorIdeal_of_isPeriodicWith ht_per_c')
  have hg_coeff : ∀ w : Grid d, g.coeff w = f.coeff (w - t) - f.coeff w := by
    intro w
    have hg_eq : g = uMonomialC d t * f - f := by
      dsimp [g]; rw [diffBinomialC_def]; ring
    rw [hg_eq, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_uMonomialC_mul]
  have hg0_ne : g.coeff 0 ≠ 0 := by
    rw [hg_coeff 0, zero_sub]
    have hnot : -t ∉ polySupport f := by
      intro hmem
      have h1 := hsupp_nonneg (-t) hmem
      rw [gridToEuclidean_neg, inner_neg_left] at h1
      linarith
    rw [mem_polySupport_iff, not_not] at hnot
    rw [hnot, zero_sub, neg_ne_zero]
    exact mem_polySupport_iff.mp h0
  have hg0_mem : (0 : Grid d) ∈ polySupport g := mem_polySupport_iff.mpr hg0_ne
  have hg_supp_pos : ∀ w ∈ (polySupport g).erase 0, 0 < inner ℝ (gridToEuclidean w) u := by
    intro w hw
    have hw_ne : w ≠ 0 := (Finset.mem_erase.mp hw).1
    have hw_mem : w ∈ polySupport g := (Finset.mem_erase.mp hw).2
    rw [mem_polySupport_iff, hg_coeff w] at hw_mem
    by_cases hfw : f.coeff w = 0
    · rw [hfw, sub_zero] at hw_mem
      have hwt : w - t ∈ polySupport f := mem_polySupport_iff.mpr hw_mem
      have h1 := hsupp_nonneg (w - t) hwt
      have h2 : inner ℝ (gridToEuclidean w) u =
          inner ℝ (gridToEuclidean (w - t)) u + inner ℝ (gridToEuclidean t) u := by
        rw [gridToEuclidean_sub, inner_sub_left, sub_add_cancel]
      linarith
    · exact hsupp_pos w (mem_polySupport_iff.mpr hfw) hw_ne
  let W : Finset (Grid d) := ((polySupport g).erase 0).image (- ·)
  have hW_half : ∀ z ∈ W, z ∈ discreteHalfSpace u := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rw [mem_discreteHalfSpace_iff, gridToEuclidean_neg, inner_neg_left, neg_lt_zero]
    exact hg_supp_pos w hw
  refine eq_of_agree_on_discreteHalfSpace_of_window hW_half hagree fun y hy ↦ ?_
  have hdiff : convolveC g c y - convolveC g c' y = 0 := by
    rw [congrFun hg_c y, congrFun hg_c' y, sub_self]
  simp only [convolveC_apply] at hdiff
  rw [← Finset.sum_sub_distrib] at hdiff
  change ∑ w ∈ polySupport g, (g.coeff w * (c (y - w) : ℂ) - g.coeff w * (c' (y - w) : ℂ)) = 0
    at hdiff
  rw [← Finset.add_sum_erase (polySupport g) _ hg0_mem] at hdiff
  have hsum_zero : ∑ w ∈ (polySupport g).erase 0,
      (g.coeff w * (c (y - w) : ℂ) - g.coeff w * (c' (y - w) : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hzw : -w ∈ W := Finset.mem_image.mpr ⟨w, hw, rfl⟩
    have hyw : c (y - w) = c' (y - w) := by
      simpa [sub_eq_add_neg] using hy (-w) hzw
    rw [hyw, sub_self]
  rw [hsum_zero, add_zero, sub_zero, ← mul_sub, mul_eq_zero] at hdiff
  rcases hdiff with h0_eq | hcy
  · exact (hg0_ne h0_eq).elim
  · exact Int.cast_injective (sub_eq_zero.mp hcy)

/-! ### Theorem 2: Boyle–Lind finiteness and strong periodicity -/

/-- Every configuration in a finite translation-invariant set
$X \subseteq \mathbb{Z}^{\mathbb{Z}^d}$ is strongly periodic. -/
theorem isStronglyPeriodic_of_finite_invariant {X : Set (IntConfig d)} (hX : X.Finite)
    (hshift : ∀ t : Grid d, MapsTo (translate t) X X) {c : IntConfig d} (hc : c ∈ X) :
    IsStronglyPeriodic c := by
  have : Finite X := hX
  have hcoord : ∀ i : Fin d, ∃ m : ℕ, 0 < m ∧ IsPeriodicWith c ((m : ℤ) • stdBasisInt d i) := by
    intro i
    let φ : ℕ → X := fun n ↦ ⟨translate ((n : ℤ) • stdBasisInt d i) c, hshift _ hc⟩
    obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite φ
    have hval : translate ((n₁ : ℤ) • stdBasisInt d i) c =
        translate ((n₂ : ℤ) • stdBasisInt d i) c := congrArg Subtype.val heq
    clear heq
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ hne.symm hval.symm (hne.lt_or_gt.resolve_left hlt)
    refine ⟨n₂ - n₁, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [isPeriodicWith_iff]
    intro u
    have hu := congrFun hval (u - (n₁ : ℤ) • stdBasisInt d i)
    simp only [translate_apply] at hu
    have hsub : u - (n₁ : ℤ) • stdBasisInt d i + (n₂ : ℤ) • stdBasisInt d i =
        u + ((n₂ - n₁ : ℕ) : ℤ) • stdBasisInt d i := by
      rw [Nat.cast_sub hlt.le, sub_smul, sub_add_eq_add_sub, add_sub_assoc]
    rw [sub_add_cancel, hsub] at hu
    exact hu.symm
  choose m hm_pos hm_per using hcoord
  refine ⟨fun i ↦ (m i : ℤ) • stdBasisInt d i, ?_, hm_per⟩
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hgi := congrFun hg i
  have hgi' : g i * (m i : ℝ) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gridToReal_apply, stdBasisInt_apply,
      hi] using hgi
  exact (mul_eq_zero.mp hgi').resolve_right (Nat.cast_ne_zero.mpr (hm_pos i).ne')

private lemma finite_of_determined_on_bounded_norm {X : Set (IntConfig d)}
    (hfin : HasFiniteAlphabet X) (R : ℕ)
    (hdet : ∀ ⦃c c' : IntConfig d⦄, c ∈ X → c' ∈ X →
      (∀ x : Grid d, ∑ i : Fin d, (x i).natAbs ^ 2 ≤ R → c x = c' x) → c = c') :
    X.Finite := by
  classical
  let B : Finset (Grid d) :=
    Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(R : ℤ)) (R : ℤ))
  have hB : ∀ x : Grid d, ∑ i : Fin d, (x i).natAbs ^ 2 ≤ R → x ∈ B := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi : (x i).natAbs ≤ R := by
      have h1 : (x i).natAbs ≤ (x i).natAbs ^ 2 := by
        rw [sq]; exact Nat.le_mul_self (x i).natAbs
      have h2 : (x i).natAbs ^ 2 ≤ ∑ j : Fin d, (x j).natAbs ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (x j).natAbs ^ 2)
          (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact h1.trans (h2.trans hx)
    have hiZ : |x i| ≤ (R : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Nat.cast_le.mpr hi
    exact abs_le.mp hiZ
  let A : Set ℤ := ⋃ c ∈ X, Set.range c
  have : Finite A := hfin
  let res : X → (B → A) := fun c x ↦
    ⟨c.1 x.1, Set.mem_biUnion c.2 (Set.mem_range_self x.1)⟩
  have hres_inj : Injective res := by
    intro c₁ c₂ h
    ext x
    refine congrFun (hdet c₁.2 c₂.2 fun y hy ↦ ?_) x
    have hyB : y ∈ B := hB y hy
    exact congrArg Subtype.val (congrFun h ⟨y, hyB⟩)
  exact Set.finite_coe_iff.mp (Finite.of_injective res hres_inj)

/-- A closed, translation-invariant, finite-alphabet set of integer configurations $X$ that is
deterministic in every non-zero direction is finite, and hence contains only strongly periodic
configurations. -/
theorem finite_of_isDeterministicInEveryDir {X : Set (IntConfig d)} (hclosed : IsClosed X)
    (hshift : ∀ t : Grid d, MapsTo (translate t) X X) (hfin : HasFiniteAlphabet X)
    (hdet : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → IsDeterministicInDir X u) :
    X.Finite ∧ ∀ c ∈ X, IsStronglyPeriodic c := by
  suffices hX_fin : X.Finite from
    ⟨hX_fin, fun c hc ↦ isStronglyPeriodic_of_finite_invariant hX_fin hshift hc⟩
  by_cases hd : d = 0
  · refine finite_of_determined_on_bounded_norm hfin 0 fun c c' _ _ hagree ↦ ?_
    ext x
    refine hagree x ?_
    subst hd
    simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    have hK : IsCompact X := isCompact_of_isClosed_of_hasFiniteAlphabet hclosed hfin
    let S_unit : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
    have hS_comp : IsCompact S_unit := isCompact_sphere 0 1
    have hwin : ∀ u : EuclideanSpace ℝ (Fin d),
        ∃ W : Finset (Grid d), (u ∈ S_unit → (↑W : Set (Grid d)) ⊆ discreteHalfSpace u ∧
          ∀ ⦃c c' : IntConfig d⦄, c ∈ X → c' ∈ X → (∀ x ∈ W, c x = c' x) → c 0 = c' 0) := by
      intro u
      by_cases hu : u ∈ S_unit
      · have hu_ne : u ≠ 0 := by
          intro h0
          have hu' : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := hu
          rw [Metric.mem_sphere, h0, dist_self] at hu'
          norm_num at hu'
        obtain ⟨W, hW_sub, hW_det⟩ := exists_finset_window_of_det_at_zero hK
          (fun c c' hc hc' h ↦ congrFun (hdet u hu_ne hc hc' h) 0)
        exact ⟨W, fun _ ↦ ⟨hW_sub, hW_det⟩⟩
      · exact ⟨∅, fun h ↦ (hu h).elim⟩
    choose W hW using hwin
    let δ : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
      if h : (W u).Nonempty then
        -((W u).sup' h (fun z ↦ inner ℝ (gridToEuclidean z) u)) / 2
      else 1
    have hδ_pos : ∀ u ∈ S_unit, 0 < δ u := by
      intro u hu
      dsimp [δ]
      split_ifs with hne
      · have hsup : (W u).sup' hne (fun z ↦ inner ℝ (gridToEuclidean z) u) < 0 :=
          (Finset.sup'_lt_iff hne).mpr fun z hz ↦ (hW u hu).1 hz
        linarith
      · norm_num
    have hδ_le : ∀ u ∈ S_unit, ∀ z ∈ W u, inner ℝ (gridToEuclidean z) u < -δ u := by
      intro u hu z hz
      have hne : (W u).Nonempty := ⟨z, hz⟩
      have hsup : (W u).sup' hne (fun z ↦ inner ℝ (gridToEuclidean z) u) < 0 :=
        (Finset.sup'_lt_iff hne).mpr fun w hw ↦ (hW u hu).1 hw
      have hz_le : inner ℝ (gridToEuclidean z) u ≤
          (W u).sup' hne (fun w ↦ inner ℝ (gridToEuclidean w) u) :=
        Finset.le_sup' (fun w ↦ inner ℝ (gridToEuclidean w) u) hz
      have hδ_eq : δ u = -((W u).sup' hne (fun w ↦ inner ℝ (gridToEuclidean w) u)) / 2 := by
        simp [δ, hne]
      linarith
    let U : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) := fun u ↦
      ⋂ z ∈ W u, {v : EuclideanSpace ℝ (Fin d) | inner ℝ (gridToEuclidean z) v < -δ u}
    have hU_open : ∀ u : EuclideanSpace ℝ (Fin d), IsOpen (U u) := fun u ↦
      (W u).finite_toSet.isOpen_biInter fun z _ ↦
        isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hU_cov : S_unit ⊆ ⋃ u ∈ S_unit, U u := fun u hu ↦
      Set.mem_biUnion hu (Set.mem_biInter fun z hz ↦ hδ_le u hu z hz)
    obtain ⟨F_set, hF_sub, hF_fin, hF_cov⟩ :=
      hS_comp.elim_finite_subcover_image (fun u _ ↦ hU_open u) hU_cov
    let F : Finset (EuclideanSpace ℝ (Fin d)) := hF_fin.toFinset
    let δ_min : ℝ := if hF : F.Nonempty then F.inf' hF δ else 1
    have hδ_min_pos : 0 < δ_min := by
      dsimp [δ_min]
      split_ifs with hF
      · exact (Finset.lt_inf'_iff hF).mpr fun u hu ↦ hδ_pos u (hF_sub (hF_fin.mem_toFinset.mp hu))
      · norm_num
    have hδ_min_le : ∀ u ∈ F, δ_min ≤ δ u := by
      intro u hu
      have hF : F.Nonempty := ⟨u, hu⟩
      have hδ_min_eq : δ_min = F.inf' hF δ := by simp [δ_min, hF]
      rw [hδ_min_eq]
      exact Finset.inf'_le δ hu
    let R_max : ℝ := ∑ u ∈ F, ∑ z ∈ W u, ‖gridToEuclidean z‖ ^ 2
    have hR_max_le : ∀ u ∈ F, ∀ z ∈ W u, ‖gridToEuclidean z‖ ^ 2 ≤ R_max := by
      intro u hu z hz
      have h1 : ‖gridToEuclidean z‖ ^ 2 ≤ ∑ w ∈ W u, ‖gridToEuclidean w‖ ^ 2 :=
        Finset.single_le_sum (f := fun w ↦ ‖gridToEuclidean w‖ ^ 2) (fun w _ ↦ sq_nonneg _) hz
      have h2 : ∑ w ∈ W u, ‖gridToEuclidean w‖ ^ 2 ≤ R_max :=
        Finset.single_le_sum (f := fun u' ↦ ∑ w ∈ W u', ‖gridToEuclidean w‖ ^ 2)
          (fun u' _ ↦ Finset.sum_nonneg fun w _ ↦ sq_nonneg _) hu
      exact h1.trans h2
    have hR_max_nonneg : 0 ≤ R_max :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun z _ ↦ sq_nonneg _
    let M : ℝ := R_max / (2 * δ_min) + 1
    have hM_pos : 0 < M := by positivity
    let R_nat : ℕ := Nat.ceil (M ^ 2)
    refine finite_of_determined_on_bounded_norm hfin R_nat fun c c' hc hc' hagree ↦ ?_
    have hind : ∀ (n : ℕ) (x : Grid d), ∑ i : Fin d, (x i).natAbs ^ 2 = n → c x = c' x := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro x hxn
        by_cases hle : n ≤ R_nat
        · exact hagree x (hxn.trans_le hle)
        · have hlt : R_nat < n := not_le.mp hle
          have hnorm_sq : (n : ℝ) = ‖gridToEuclidean x‖ ^ 2 := by
            rw [← hxn, norm_sq_gridToEuclidean_eq_sum_natAbs_sq]
          have hM_lt_sq : M ^ 2 < ‖gridToEuclidean x‖ ^ 2 := by
            have h1 : M ^ 2 ≤ (R_nat : ℝ) := Nat.le_ceil (M ^ 2)
            have h2 : (R_nat : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hlt
            linarith
          have hM_lt : M < ‖gridToEuclidean x‖ := by
            nlinarith [norm_nonneg (gridToEuclidean x)]
          have hx_pos : 0 < ‖gridToEuclidean x‖ := hM_pos.trans hM_lt
          let v : EuclideanSpace ℝ (Fin d) := (‖gridToEuclidean x‖⁻¹) • gridToEuclidean x
          have hv_mem : v ∈ S_unit := by
            rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_norm, inv_mul_cancel₀ hx_pos.ne']
          rcases Set.mem_iUnion₂.mp (hF_cov hv_mem) with ⟨u, huF_set, hvU⟩
          have huF : u ∈ F := hF_fin.mem_toFinset.mpr huF_set
          have huS : u ∈ S_unit := hF_sub huF_set
          have hstep : (∀ z ∈ W u, c (x + z) = c' (x + z)) → c x = c' x := by
            intro hxz
            have h0x := (hW u huS).2 (hshift x hc) (hshift x hc') fun z hz ↦ by
              simpa [translate_apply, add_comm] using hxz z hz
            simpa [translate_apply] using h0x
          refine hstep fun z hz ↦ ?_
          have hvz : inner ℝ (gridToEuclidean z) v < -δ u :=
            Set.mem_iInter₂.mp hvU z hz
          rw [inner_smul_right, ← div_eq_inv_mul, div_lt_iff₀ hx_pos] at hvz
          have hinner_lt : 2 * inner ℝ (gridToEuclidean x) (gridToEuclidean z) +
              ‖gridToEuclidean z‖ ^ 2 < 0 := by
            have h1 : δ_min ≤ δ u := hδ_min_le u huF
            have h2 : ‖gridToEuclidean z‖ ^ 2 ≤ R_max := hR_max_le u huF z hz
            have h2δ : 0 < 2 * δ_min := by positivity
            have h3 : R_max < ‖gridToEuclidean x‖ * (2 * δ_min) := by
              have hdiv : R_max / (2 * δ_min) < ‖gridToEuclidean x‖ := by
                dsimp [M] at hM_lt; linarith
              exact (div_lt_iff₀ h2δ).mp hdiv
            rw [real_inner_comm (gridToEuclidean z) (gridToEuclidean x)]
            nlinarith
          have hnorm_add : ‖gridToEuclidean (x + z)‖ ^ 2 < ‖gridToEuclidean x‖ ^ 2 := by
            rw [gridToEuclidean_add, norm_add_sq_real]
            linarith
          have hnat_lt : ∑ i : Fin d, ((x + z) i).natAbs ^ 2 < n := by
            rw [← Nat.cast_lt (α := ℝ), hnorm_sq, ← norm_sq_gridToEuclidean_eq_sum_natAbs_sq]
            exact hnorm_add
          exact ih _ hnat_lt (x + z) rfl
    ext x
    exact hind _ x rfl

/-! ### Lemma 3: Product of difference binomials and expansive subspaces -/

/-- If a product of difference binomials $(\vec{x}^{\vec{t}_1} - 1)\cdots(\vec{x}^{\vec{t}_m} - 1)$
lies in $\mathrm{Per}(X)$, $\vec{v} \neq \vec{0}$, and $\langle \vec{t}_i, \vec{v} \rangle \neq 0$
for all $i$, then $X$ is deterministic in direction $\vec{v}$. -/
theorem isDeterministicInDir_of_prod_diffBinomialC_mem_periodizer {X : Set (IntConfig d)}
    {m : ℕ} {t : Fin m → Grid d}
    (hper : (∏ i : Fin m, diffBinomialC d (t i)) ∈ subshiftPeriodizerIdeal X)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (ht : ∀ i : Fin m, inner ℝ (gridToEuclidean (t i)) v ≠ 0) :
    IsDeterministicInDir X v := by
  let t' : Fin m → Grid d := fun i ↦
    if 0 < inner ℝ (gridToEuclidean (t i)) v then t i else -t i
  let unitFactor : Fin m → LaurentPolyC d := fun i ↦
    if 0 < inner ℝ (gridToEuclidean (t i)) v then 1 else -uMonomialC d (-t i)
  have hfactor : ∀ i : Fin m, diffBinomialC d (t' i) = unitFactor i * diffBinomialC d (t i) := by
    intro i
    dsimp [t', unitFactor]
    split_ifs with hpos
    · rw [one_mul]
    · rw [diffBinomialC_def, diffBinomialC_def]
      have hmul : uMonomialC d (-t i) * uMonomialC d (t i) = 1 := by
        rw [uMonomialC_mul, neg_add_cancel, uMonomialC_zero]
      calc
        uMonomialC d (-t i) - 1 =
            uMonomialC d (-t i) - uMonomialC d (-t i) * uMonomialC d (t i) := by rw [hmul]
        _ = -uMonomialC d (-t i) * (uMonomialC d (t i) - 1) := by ring
  have ht'_pos : ∀ i : Fin m, 0 < inner ℝ (gridToEuclidean (t' i)) v := by
    intro i
    dsimp [t']
    split_ifs with hpos
    · exact hpos
    · rw [gridToEuclidean_neg, inner_neg_left, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp hpos) (ht i)
  let g : LaurentPolyC d := ∏ i : Fin m, diffBinomialC d (t' i)
  have hg_per : g ∈ subshiftPeriodizerIdeal X := by
    have hg_eq : g = (∏ i : Fin m, unitFactor i) * (∏ i : Fin m, diffBinomialC d (t i)) := by
      dsimp [g]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ hfactor i
    rw [hg_eq]
    exact Ideal.mul_mem_left _ _ hper
  have hg_prop : ∀ s : Finset (Fin m),
      (∏ i ∈ s, diffBinomialC d (t' i)).coeff 0 = (-1 : ℂ) ^ s.card ∧
        ∀ w ∈ polySupport (∏ i ∈ s, diffBinomialC d (t' i)),
          w ≠ 0 → 0 < inner ℝ (gridToEuclidean w) v := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
      refine ⟨?_, fun w hw hne ↦ ?_⟩
      · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
        simp
      · rw [← uMonomialC_zero, polySupport_uMonomialC, Finset.mem_singleton] at hw
        exact (hne hw).elim
    | cons i s hi ih =>
      rcases ih with ⟨ih0, ih_pos⟩
      let gs : LaurentPolyC d := ∏ j ∈ s, diffBinomialC d (t' j)
      have ih_nonneg : ∀ z ∈ polySupport gs, 0 ≤ inner ℝ (gridToEuclidean z) v := by
        intro z hz
        by_cases hne : z = 0
        · subst hne; simp
        · exact (ih_pos z hz hne).le
      have hcoeff_cons : ∀ w : Grid d,
          (diffBinomialC d (t' i) * gs).coeff w = gs.coeff (w - t' i) - gs.coeff w := by
        intro w
        rw [diffBinomialC_def, sub_mul, one_mul, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub,
          Pi.sub_apply, coeff_uMonomialC_mul]
      rw [Finset.prod_cons, Finset.card_cons]
      refine ⟨?_, fun w hw hne ↦ ?_⟩
      · rw [hcoeff_cons 0, zero_sub]
        have hnot : -t' i ∉ polySupport gs := by
          intro hmem
          have h1 := ih_nonneg (-t' i) hmem
          have h2 := ht'_pos i
          rw [gridToEuclidean_neg, inner_neg_left] at h1
          linarith
        rw [mem_polySupport_iff, not_not] at hnot
        rw [hnot, zero_sub, ih0, pow_succ, mul_neg_one]
      · rw [mem_polySupport_iff, hcoeff_cons w] at hw
        by_cases hgsw : gs.coeff w = 0
        · rw [hgsw, sub_zero] at hw
          have h1 := ih_nonneg (w - t' i) (mem_polySupport_iff.mpr hw)
          have h2 := ht'_pos i
          have h3 : inner ℝ (gridToEuclidean w) v =
              inner ℝ (gridToEuclidean (w - t' i)) v + inner ℝ (gridToEuclidean (t' i)) v := by
            rw [gridToEuclidean_sub, inner_sub_left, sub_add_cancel]
          linarith
        · exact ih_pos w (mem_polySupport_iff.mpr hgsw) hne
  rcases hg_prop Finset.univ with ⟨hg0, hg_pos⟩
  have hg0_mem : (0 : Grid d) ∈ polySupport g := by
    rw [mem_polySupport_iff]
    change (∏ i : Fin m, diffBinomialC d (t' i)).coeff 0 ≠ 0
    rw [hg0]
    exact pow_ne_zero _ (by norm_num)
  refine isDeterministicInDir_of_periodizer_corner hg_per hg0_mem hv fun w hw hne ↦ ?_
  rw [mem_discreteHalfSpace_iff, gridToEuclidean_neg, inner_neg_left, neg_lt_zero]
  exact hg_pos w hw hne

/-- If $(\vec{x}^{\vec{t}_1} - 1)\cdots(\vec{x}^{\vec{t}_m} - 1) \in \mathrm{Ann}(X)$ for a set
of integer configurations $X$, $S = \langle \vec{u} \rangle^\perp$ with $\vec{u} \neq \vec{0}$, and
$\vec{t}_i \notin S$ for all $i \in \{1, \dots, m\}$, then $S$ is an expansive subspace for
$X$. -/
theorem isExpansiveSubspace_of_prod_diffBinomialC_mem_annihilator {X : Set (IntConfig d)}
    {m : ℕ} {t : Fin m → Grid d}
    (hann : (∏ i : Fin m, diffBinomialC d (t i)) ∈ subshiftAnnihilatorIdeal X)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ≠ 0) (hS : S = orthogonalHyperplane u)
    (ht : ∀ i : Fin m, gridToEuclidean (t i) ∉ S) :
    IsExpansiveSubspace X S := by
  have hper : (∏ i : Fin m, diffBinomialC d (t i)) ∈ subshiftPeriodizerIdeal X :=
    subshiftAnnihilatorIdeal_le_subshiftPeriodizerIdeal X hann
  have htu : ∀ i : Fin m, inner ℝ (gridToEuclidean (t i)) u ≠ 0 := by
    intro i
    have hi := ht i
    rwa [hS, mem_orthogonalHyperplane_iff, real_inner_comm] at hi
  have ht_negu : ∀ i : Fin m, inner ℝ (gridToEuclidean (t i)) (-u) ≠ 0 := by
    intro i
    rw [inner_neg_right, neg_ne_zero]
    exact htu i
  refine ⟨u, hu, hS,
    isDeterministicInDir_of_prod_diffBinomialC_mem_periodizer hper hu htu,
    isDeterministicInDir_of_prod_diffBinomialC_mem_periodizer hper (neg_ne_zero.mpr hu) ht_negu⟩

end Papers.arxiv_2301_06868
