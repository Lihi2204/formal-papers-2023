module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Comăneci, "Tropical convexity in
   location problems", arXiv:2307.04465, https://arxiv.org/abs/2307.04465, DOI:
   https://doi.org/10.1007/s00186-024-00869-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04465.Quasiconvex

/-!
# Tropically Convex Location Problems, Uniqueness, and Regularization

Formalization of Section 5 (`\label{sec:locProb}`, lines 815–901) and Corollary `\label{cor:reg}`
(lines 1056–1058) of Andrei Comăneci, *Tropical convexity in location problems*
(`arXiv:2307.04465v1`, `main.tex`):

1. **General tropically convex location problems (Theorem `\label{th:locationTropConv}`,
   lines 834–864, and coordinate-wise strictness at line 1052)**:
   - `Papers.arxiv_2307_04465.locationObj`: aggregated objective
     $h(x) = g(f_1(x), \dots, f_m(x))$.
   - `Papers.arxiv_2307_04465.exists_mem_maxTropHull_locationObj_le` and
     `Papers.arxiv_2307_04465.exists_mem_maxTropHull_isMinOn_locationObj`: when each $f_i$ is
     nonnegative and $\triangle$-star-quasiconvex with kernel $v_i$ ($m \ge 1$) and $g$ is
     monotone on $\mathbb{R}^m_{\ge 0}$, every point $x$ admits
     $x^\star \in \mathrm{tconv}^{\max}(v_1, \dots, v_m)$ with $h(x^\star) \le h(x)$.
   - `Papers.arxiv_2307_04465.mem_maxTropHull_of_isMinOn_locationObj_of_coord` and
     `Papers.arxiv_2307_04465.mem_maxTropHull_of_isMinOn_locationObj`: if $g$ is strictly
     monotone in coordinate $i_0$ on $\mathbb{R}^m_{\ge 0}$ and $f_{i_0}$ is strictly
     $\triangle$-star-quasiconvex with kernel $v_{i_0}$, every global minimizer of $h$ lies in
     $\mathrm{tconv}^{\max}(v_1, \dots, v_m)$.
2. **Regularization inside the hull (Corollary `\label{cor:reg}`, lines 1056–1058)**:
   `Papers.arxiv_2307_04465.mem_maxTropHull_of_isMinOn_regularized`: adding
   $\lambda f_{\mathrm{reg}}(x)$ ($\lambda > 0$) with $f_{\mathrm{reg}}$ strictly
   $\triangle$-star-quasiconvex at a kernel $v_0 \in \mathrm{tconv}^{\max}(v_1, \dots, v_m)$ forces
   all global minimizers of $h(x) + \lambda f_{\mathrm{reg}}(x)$ into
   $\mathrm{tconv}^{\max}(v_1, \dots, v_m)$.
3. **Strict convexity and unique minimizers (Lemma `\label{lem:unique-sol}`, lines 878–900)**:
   `Papers.arxiv_2307_04465.strictConvexOn_locationObj` and
   `Papers.arxiv_2307_04465.subsingleton_isMinOn_locationObj`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2307.04465v1`, lines 815–901 and
1052–1058):
* Theorem `\label{th:locationTropConv}` (lines 834–864) & line 1052:
  `exists_mem_maxTropHull_locationObj_le`, `exists_mem_maxTropHull_isMinOn_locationObj`,
  `mem_maxTropHull_of_isMinOn_locationObj_of_coord`, `mem_maxTropHull_of_isMinOn_locationObj`.
* Lemma `\label{lem:unique-sol}` (lines 878–900):
  `strictConvexOn_locationObj_of_exists_strictConvex`,
  `strictConvexOn_locationObj_of_strictGauge_not_collinear`, `strictConvexOn_locationObj`,
  `subsingleton_isMinOn_locationObj`.
* Corollary `\label{cor:reg}` (lines 1056–1058): `mem_maxTropHull_of_isMinOn_regularized`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04465

open PaperLib.Tropical Convex

open scoped ENNReal NNReal

/-! ### 1. General Tropical Location Problems and Regularization -/

section ObjectiveDefs

/-- The aggregated location objective `h(x) = g (f_1(x), ..., f_m(x))`. -/
def locationObj {ι : Type*} {m : ℕ} (f : Fin m → ProjTorus ι → ℝ) (g : (Fin m → ℝ) → ℝ)
    (x : ProjTorus ι) : ℝ :=
  g fun i ↦ f i x

/-- Definitional expansion of `locationObj`. -/
@[simp] theorem locationObj_def {ι : Type*} {m : ℕ} (f : Fin m → ProjTorus ι → ℝ)
    (g : (Fin m → ℝ) → ℝ) (x : ProjTorus ι) :
    locationObj f g x = g fun i ↦ f i x := by rfl

/-- Coordinate-wise strict monotonicity of `g : (κ → ℝ) → ℝ` on a set `S` in coordinate `i₀`. -/
def StrictMonoInCoord {κ : Type*} (g : (κ → ℝ) → ℝ) (S : Set (κ → ℝ)) (i₀ : κ) : Prop :=
  ∀ ⦃a b : κ → ℝ⦄, a ∈ S → b ∈ S → a ≤ b → a i₀ < b i₀ → g a < g b

/-- Definitional expansion of `StrictMonoInCoord`. -/
theorem strictMonoInCoord_def {κ : Type*} (g : (κ → ℝ) → ℝ) (S : Set (κ → ℝ)) (i₀ : κ) :
    StrictMonoInCoord g S i₀ =
      (∀ ⦃a b : κ → ℝ⦄, a ∈ S → b ∈ S → a ≤ b → a i₀ < b i₀ → g a < g b) := by rfl

/-- Global strict monotonicity on `S` implies coordinate-wise strict monotonicity in every
coordinate. -/
theorem StrictMonoOn.strictMonoInCoord {κ : Type*} {g : (κ → ℝ) → ℝ} {S : Set (κ → ℝ)}
    (hg : StrictMonoOn g S) (i₀ : κ) : StrictMonoInCoord g S i₀ :=
  fun _ _ ha hb hle hlt ↦ hg ha hb (Pi.lt_def.mpr ⟨hle, i₀, hlt⟩)

end ObjectiveDefs

section GeneralLocation

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private def activeDropCoords {m : ℕ} (v : Fin m → ProjTorus ι) (x : ProjTorus ι) : Set ι :=
  {k | ∀ i : Fin m, canonCoord (x - v i) k ≠ 0}

private lemma mem_activeDropCoords_iff {m : ℕ} {v : Fin m → ProjTorus ι} {x : ProjTorus ι}
    {k : ι} :
    k ∈ activeDropCoords v x ↔ ∀ i : Fin m, canonCoord (x - v i) k ≠ 0 := Iff.rfl

private lemma mem_maxTropHull_range_iff_activeDropCoords_eq_empty {m : ℕ}
    (v : Fin m → ProjTorus ι) (x : ProjTorus ι) :
    x ∈ maxTropHull (Set.range v) ↔ activeDropCoords v x = ∅ := by
  rw [mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero, Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun k ↦ ?_
  simp only [mem_activeDropCoords_iff, Set.mem_range, exists_exists_eq_and, not_forall, not_not]

private lemma canonCoord_sub_single_drop [DecidableEq ι] (v x : ProjTorus ι) {ℓ : ι} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ canonCoord (x - v) ℓ) :
    canonCoord ((x - projTorusMk (Pi.single ℓ δ)) - v) =
      canonCoord (x - v) - Pi.single ℓ δ := by
  set u : ι → ℝ := canonCoord (x - v)
  set p : ι → ℝ := Pi.single ℓ δ
  obtain ⟨k₀, hk₀⟩ := exists_canonCoord_eq_zero (x - v)
  have hnonneg : ∀ j : ι, 0 ≤ u j - p j := by
    intro j
    by_cases hj : j = ℓ
    · subst hj
      simp only [p, Pi.single_eq_same]
      exact sub_nonneg.mpr hδ_le
    · simp only [p, Pi.single_eq_of_ne hj, sub_zero]
      exact canonCoord_nonneg (x - v) j
  have hzero : ∃ k : ι, u k - p k = 0 := by
    by_cases hkℓ : k₀ = ℓ
    · subst hkℓ
      refine ⟨k₀, ?_⟩
      have hδ_eq : δ = 0 := le_antisymm (hδ_le.trans_eq hk₀) hδ0
      have hu : u k₀ = 0 := hk₀
      simp only [p, Pi.single_eq_same, hu, hδ_eq, sub_self]
    · refine ⟨k₀, ?_⟩
      have hu : u k₀ = 0 := hk₀
      simp only [p, Pi.single_eq_of_ne hkℓ, sub_zero, hu]
  have hproj : projTorusMk (u - p) = (x - projTorusMk p) - v := by
    rw [map_sub, projTorusMk_canonCoord]
    abel
  rw [← hproj]
  exact canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr ⟨hnonneg, hzero⟩)

private lemma exists_point_descent_step {m : ℕ} [NeZero m]
    (v : Fin m → ProjTorus ι) {x : ProjTorus ι} (hx : x ∉ maxTropHull (Set.range v)) :
    ∃ y : ProjTorus ι,
      (activeDropCoords v y).ncard < (activeDropCoords v x).ncard ∧
      ∀ i : Fin m, canonCoord (y - v i) < canonCoord (x - v i) := by
  classical
  have hne : (activeDropCoords v x).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact hx ((mem_maxTropHull_range_iff_activeDropCoords_eq_empty v x).mpr hemp)
  obtain ⟨ℓ, hℓ⟩ := hne
  set δ_vec : Fin m → ℝ := fun i ↦ canonCoord (x - v i) ℓ
  have hδ_pos : ∀ i : Fin m, 0 < δ_vec i := fun i ↦
    (canonCoord_nonneg (x - v i) ℓ).lt_of_ne' (mem_activeDropCoords_iff.mp hℓ i)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty δ_vec
  set δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_vec
  have hδ_gt : 0 < δ := hi₀.symm ▸ hδ_pos i₀
  set y : ProjTorus ι := x - projTorusMk (Pi.single ℓ δ)
  have hcoord : ∀ i : Fin m, canonCoord (y - v i) = canonCoord (x - v i) - Pi.single ℓ δ :=
    fun i ↦ canonCoord_sub_single_drop (v i) x hδ_gt.le (Finset.inf'_le δ_vec (Finset.mem_univ i))
  have hlt : ∀ i : Fin m, canonCoord (y - v i) < canonCoord (x - v i) := by
    intro i
    rw [hcoord i, Pi.lt_def]
    refine ⟨fun j ↦ ?_, ℓ, ?_⟩
    · by_cases hj : j = ℓ
      · subst hj
        simp only [Pi.sub_apply, Pi.single_eq_same]
        linarith
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
        exact le_rfl
    · simp only [Pi.sub_apply, Pi.single_eq_same]
      linarith
  have hℓ_not : ℓ ∉ activeDropCoords v y := by
    rw [mem_activeDropCoords_iff]
    push Not
    refine ⟨i₀, ?_⟩
    rw [hcoord i₀]
    simp only [Pi.sub_apply, Pi.single_eq_same]
    have hδ_eq : δ = δ_vec i₀ := hi₀
    dsimp [δ_vec] at hδ_eq
    linarith
  have hsub : activeDropCoords v y ⊂ activeDropCoords v x := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun hEq ↦ hℓ_not (hEq ▸ hℓ)⟩
    rw [mem_activeDropCoords_iff] at hk ⊢
    rintro i hxi
    have hk_ne : k ≠ ℓ := fun hkℓ ↦ mem_activeDropCoords_iff.mp hℓ i (hkℓ ▸ hxi)
    have hyk : canonCoord (y - v i) k = 0 := by
      rw [hcoord i]
      simp only [Pi.sub_apply, Pi.single_eq_of_ne hk_ne, sub_zero, hxi]
    exact hk i hyk
  exact ⟨y, Set.ncard_lt_ncard hsub (Set.toFinite _), hlt⟩

/-- **Theorem `\label{th:locationTropConv}` (part 1 — existence in the hull)**:
Given `v : Fin m → ProjTorus ι` (`[NeZero m]`), nonnegative `△`-star-quasiconvex functions
`f i` with kernel `v i`, and `g : (Fin m → ℝ) → ℝ` monotone on `orthantNonneg (Fin m)`, every
`x : ProjTorus ι` admits `xOpt ∈ maxTropHull (Set.range v)` with
`locationObj f g xOpt ≤ locationObj f g x`. -/
theorem exists_mem_maxTropHull_locationObj_le {m : ℕ} [NeZero m]
    (v : Fin m → ProjTorus ι) {f : Fin m → ProjTorus ι → ℝ}
    (hf : ∀ i, IsTriangStarQuasiconvex (v i) (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    {g : (Fin m → ℝ) → ℝ} (hg : MonotoneOn g (orthantNonneg (Fin m)))
    (x : ProjTorus ι) :
    ∃ xOpt ∈ maxTropHull (Set.range v), locationObj f g xOpt ≤ locationObj f g x := by
  have hrec : ∀ (k : ℕ) (z : ProjTorus ι), (activeDropCoords v z).ncard ≤ k →
      ∃ xOpt ∈ maxTropHull (Set.range v), locationObj f g xOpt ≤ locationObj f g z := by
    intro k
    induction k with
    | zero =>
      intro z hz
      have hemp : activeDropCoords v z = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero hz)
      exact ⟨z, (mem_maxTropHull_range_iff_activeDropCoords_eq_empty v z).mpr hemp, le_rfl⟩
    | succ k ih =>
      intro z hz
      by_cases hz_hull : z ∈ maxTropHull (Set.range v)
      · exact ⟨z, hz_hull, le_rfl⟩
      · obtain ⟨y, hy_card, hy_coord⟩ := exists_point_descent_step v hz_hull
        have hy_le : locationObj f g y ≤ locationObj f g z := by
          rw [locationObj_def, locationObj_def]
          refine hg (mem_orthantNonneg_iff.mpr fun i ↦ hf0 i y)
            (mem_orthantNonneg_iff.mpr fun i ↦ hf0 i z) fun i ↦ ?_
          exact (hf i).le_of_mem_geodesicSeg
            (mem_geodesicSeg_iff_canonCoord_le.mpr (hy_coord i).le)
        obtain ⟨xOpt, hxOpt_hull, hxOpt_le⟩ := ih y (by omega)
        exact ⟨xOpt, hxOpt_hull, hxOpt_le.trans hy_le⟩
  exact hrec (activeDropCoords v x).ncard x le_rfl

/-- **Theorem `\label{th:locationTropConv}` (part 1 — global minimizer in the hull)**:
Every global minimizer of `locationObj f g` yields a global minimizer inside
`maxTropHull (Set.range v)`. -/
theorem exists_mem_maxTropHull_isMinOn_locationObj {m : ℕ} [NeZero m]
    (v : Fin m → ProjTorus ι) {f : Fin m → ProjTorus ι → ℝ}
    (hf : ∀ i, IsTriangStarQuasiconvex (v i) (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    {g : (Fin m → ℝ) → ℝ} (hg : MonotoneOn g (orthantNonneg (Fin m)))
    {x : ProjTorus ι} (hx : IsMinOn (locationObj f g) Set.univ x) :
    ∃ xOpt ∈ maxTropHull (Set.range v), IsMinOn (locationObj f g) Set.univ xOpt := by
  obtain ⟨xOpt, hxOpt_hull, hxOpt_le⟩ :=
    exists_mem_maxTropHull_locationObj_le v hf hf0 hg x
  exact ⟨xOpt, hxOpt_hull, fun z hz ↦ hxOpt_le.trans (hx hz)⟩

/-- **Theorem `\label{th:locationTropConv}` (part 2 — coordinate-wise strict variant, line 1052)**:
If `g` is strictly monotone in coordinate `i₀` on `orthantNonneg (Fin m)` and `f i₀` is strictly
`△`-star-quasiconvex with kernel `v i₀`, then every global minimizer of `locationObj f g` lies
inside `maxTropHull (Set.range v)`. -/
theorem mem_maxTropHull_of_isMinOn_locationObj_of_coord {m : ℕ} [NeZero m]
    (v : Fin m → ProjTorus ι) {f : Fin m → ProjTorus ι → ℝ}
    (hf : ∀ i, IsTriangStarQuasiconvex (v i) (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    {g : (Fin m → ℝ) → ℝ} {i₀ : Fin m}
    (hg : StrictMonoInCoord g (orthantNonneg (Fin m)) i₀)
    (hf_strict : IsStrictTriangStarQuasiconvex (v i₀) (f i₀))
    {x : ProjTorus ι} (hx : IsMinOn (locationObj f g) Set.univ x) :
    x ∈ maxTropHull (Set.range v) := by
  by_contra hx_not
  obtain ⟨y, _, hy_coord⟩ := exists_point_descent_step v hx_not
  have hyx_ne : y ≠ x := fun hEq ↦ by
    have h := hy_coord i₀
    rw [hEq] at h
    exact lt_irrefl _ h
  have hy_lt : locationObj f g y < locationObj f g x := by
    rw [locationObj_def, locationObj_def]
    refine hg (mem_orthantNonneg_iff.mpr fun i ↦ hf0 i y)
      (mem_orthantNonneg_iff.mpr fun i ↦ hf0 i x)
      (fun i ↦ (hf i).le_of_mem_geodesicSeg
        (mem_geodesicSeg_iff_canonCoord_le.mpr (hy_coord i).le)) ?_
    exact hf_strict.lt_of_mem_geodesicSeg_of_ne
      (mem_geodesicSeg_iff_canonCoord_le.mpr (hy_coord i₀).le) hyx_ne
  exact not_lt_of_ge (hx (Set.mem_univ y)) hy_lt

/-- **Theorem `\label{th:locationTropConv}` (part 2 — global strict variant, line 840)**:
If `g` is strictly monotone on `orthantNonneg (Fin m)` and at least one `f i₀` is strictly
`△`-star-quasiconvex with kernel `v i₀`, then every global minimizer of `locationObj f g` lies
inside `maxTropHull (Set.range v)`. -/
theorem mem_maxTropHull_of_isMinOn_locationObj {m : ℕ} [NeZero m]
    (v : Fin m → ProjTorus ι) {f : Fin m → ProjTorus ι → ℝ}
    (hf : ∀ i, IsTriangStarQuasiconvex (v i) (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    {g : (Fin m → ℝ) → ℝ} (hg : StrictMonoOn g (orthantNonneg (Fin m)))
    (hf_strict : ∃ i₀, IsStrictTriangStarQuasiconvex (v i₀) (f i₀))
    {x : ProjTorus ι} (hx : IsMinOn (locationObj f g) Set.univ x) :
    x ∈ maxTropHull (Set.range v) := by
  obtain ⟨i₀, hi₀⟩ := hf_strict
  exact mem_maxTropHull_of_isMinOn_locationObj_of_coord v hf hf0
    (StrictMonoOn.strictMonoInCoord hg i₀) hi₀ hx

/-- **Corollary `\label{cor:reg}` (lines 1056–1058)**:
For any `v₀ ∈ maxTropHull (Set.range v)`, nonnegative strictly `△`-star-quasiconvex `f_reg` with
kernel `v₀`, and `lam > 0`, every global minimizer of `x ↦ locationObj f g x + lam * f_reg x`
lies in `maxTropHull (Set.range v)`. -/
theorem mem_maxTropHull_of_isMinOn_regularized {m : ℕ}
    (v : Fin m → ProjTorus ι) {f : Fin m → ProjTorus ι → ℝ}
    (hf : ∀ i, IsTriangStarQuasiconvex (v i) (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    {g : (Fin m → ℝ) → ℝ} (hg : MonotoneOn g (orthantNonneg (Fin m)))
    {v₀ : ProjTorus ι} (hv₀ : v₀ ∈ maxTropHull (Set.range v))
    {f_reg : ProjTorus ι → ℝ} (hf_reg : IsStrictTriangStarQuasiconvex v₀ f_reg)
    (hf_reg0 : ∀ x, 0 ≤ f_reg x) {lam : ℝ} (hlam : 0 < lam)
    {x : ProjTorus ι}
    (hx : IsMinOn (fun z ↦ locationObj f g z + lam * f_reg z) Set.univ x) :
    x ∈ maxTropHull (Set.range v) := by
  set v' : Fin (m + 1) → ProjTorus ι := Fin.snoc v v₀
  set f' : Fin (m + 1) → ProjTorus ι → ℝ := Fin.snoc f f_reg
  set g' : (Fin (m + 1) → ℝ) → ℝ := fun y ↦ g (Fin.init y) + lam * y (Fin.last m)
  have hf' : ∀ j : Fin (m + 1), IsTriangStarQuasiconvex (v' j) (f' j) := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [v', f'] using hf_reg.isTriangStarQuasiconvex
    · simpa [v', f'] using hf i
  have hf'0 : ∀ (j : Fin (m + 1)) (z : ProjTorus ι), 0 ≤ f' j z := by
    intro j z
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [f'] using hf_reg0 z
    · simpa [f'] using hf0 i z
  have hg'_coord : StrictMonoInCoord g' (orthantNonneg (Fin (m + 1))) (Fin.last m) := by
    intro a b ha hb hle hlt
    dsimp [g']
    have hinit_a : Fin.init a ∈ orthantNonneg (Fin m) :=
      mem_orthantNonneg_iff.mpr fun i ↦ mem_orthantNonneg_iff.mp ha i.castSucc
    have hinit_b : Fin.init b ∈ orthantNonneg (Fin m) :=
      mem_orthantNonneg_iff.mpr fun i ↦ mem_orthantNonneg_iff.mp hb i.castSucc
    have hg_le : g (Fin.init a) ≤ g (Fin.init b) :=
      hg hinit_a hinit_b fun i ↦ hle i.castSucc
    have hlast_lt : lam * a (Fin.last m) < lam * b (Fin.last m) :=
      mul_lt_mul_of_pos_left hlt hlam
    linarith
  have hf'_strict : IsStrictTriangStarQuasiconvex (v' (Fin.last m)) (f' (Fin.last m)) := by
    simpa [v', f'] using hf_reg
  have hx' : IsMinOn (locationObj f' g') Set.univ x := by
    intro z hz
    have hEq : ∀ w : ProjTorus ι, locationObj f' g' w = locationObj f g w + lam * f_reg w := by
      intro w
      rw [locationObj_def, locationObj_def]
      dsimp [g', f']
      have hinit : Fin.init (fun i ↦ Fin.snoc (α := fun _ ↦ ProjTorus ι → ℝ) f f_reg i w) =
          fun i ↦ f i w := by
        ext i
        exact congrFun (Fin.snoc_castSucc (α := fun _ ↦ ProjTorus ι → ℝ) f_reg f i) w
      rw [hinit, Fin.snoc_last]
    change locationObj f' g' x ≤ locationObj f' g' z
    rw [hEq x, hEq z]
    exact hx hz
  have hx_hull' : x ∈ maxTropHull (Set.range v') :=
    mem_maxTropHull_of_isMinOn_locationObj_of_coord v' hf' hf'0 hg'_coord hf'_strict hx'
  have hrange : Set.range v' = insert v₀ (Set.range v) := by
    ext u
    simp only [v', Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨j, rfl⟩
      refine Fin.lastCases (Or.inl (by simp)) (fun i ↦ Or.inr ⟨i, by simp⟩) j
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨Fin.last m, Fin.snoc_last _ _⟩
      · exact ⟨i.castSucc, Fin.snoc_castSucc _ _ _⟩
  rwa [hrange, maxTropHull_insert_of_mem hv₀] at hx_hull'

end GeneralLocation

/-! ### 2. Strict Convexity and Uniqueness (Lemma `\label{lem:unique-sol}`) -/

section Uniqueness

/-- Collinearity of an indexed family of points `v : κ → ProjTorus ι` on a common real line
`{p + t • d | t : ℝ}`. -/
def IsCollinearPoints {ι κ : Type*} (v : κ → ProjTorus ι) : Prop :=
  ∃ p d : ProjTorus ι, ∀ i : κ, ∃ t : ℝ, v i = p + t • d

/-- Definitional expansion of `IsCollinearPoints`. -/
theorem isCollinearPoints_def {ι κ : Type*} (v : κ → ProjTorus ι) :
    IsCollinearPoints v = (∃ p d : ProjTorus ι, ∀ i : κ, ∃ t : ℝ, v i = p + t • d) := by rfl

private lemma strictConvexOn_locationObj_of_exists_strict_combo {ι : Type*} {m : ℕ}
    {f : Fin m → ProjTorus ι → ℝ} (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf0 : ∀ i x, 0 ≤ f i x) {g : (Fin m → ℝ) → ℝ}
    (hg_conv : ConvexOn ℝ (orthantNonneg (Fin m)) g)
    (hg_strict : StrictMonoOn g (orthantNonneg (Fin m)))
    (hstrict_step : ∀ ⦃x y : ProjTorus ι⦄, x ≠ y → ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
      ∃ i₀ : Fin m, f i₀ (a • x + b • y) < a * f i₀ x + b * f i₀ y) :
    StrictConvexOn ℝ Set.univ (locationObj f g) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hstrict_step hxy ha hb hab
  set u : Fin m → ℝ := fun i ↦ f i (a • x + b • y)
  set w : Fin m → ℝ := fun i ↦ a * f i x + b * f i y
  have hu_mem : u ∈ orthantNonneg (Fin m) := mem_orthantNonneg_iff.mpr fun i ↦ hf0 i _
  have hw_mem : w ∈ orthantNonneg (Fin m) := mem_orthantNonneg_iff.mpr fun i ↦
    add_nonneg (mul_nonneg ha.le (hf0 i x)) (mul_nonneg hb.le (hf0 i y))
  have huw_lt : u < w := by
    rw [Pi.lt_def]
    refine ⟨fun i ↦ ?_, i₀, hi₀⟩
    simpa [u, w, smul_eq_mul] using
      (hf_conv i).2 (Set.mem_univ x) (Set.mem_univ y) ha.le hb.le hab
  have hg_lt : g u < g w := hg_strict hu_mem hw_mem huw_lt
  have hw_eq : w = a • (fun i ↦ f i x) + b • (fun i ↦ f i y) := by
    ext i
    simp [w, smul_eq_mul]
  have hg_le : g w ≤ a * g (fun i ↦ f i x) + b * g (fun i ↦ f i y) := by
    rw [hw_eq]
    simpa [smul_eq_mul] using hg_conv.2 (mem_orthantNonneg_iff.mpr fun i ↦ hf0 i x)
      (mem_orthantNonneg_iff.mpr fun i ↦ hf0 i y) ha.le hb.le hab
  rw [locationObj_def, locationObj_def, locationObj_def]
  exact hg_lt.trans_le hg_le

/-- **Lemma `\label{lem:unique-sol}` (case a)**:
If `g` is convex and strictly monotone on `orthantNonneg (Fin m)`, each `f i` is convex and
nonnegative on `ProjTorus ι`, and at least one `f i₀` is strictly convex, then `locationObj f g`
is strictly convex on `ProjTorus ι`. -/
theorem strictConvexOn_locationObj_of_exists_strictConvex {ι : Type*} {m : ℕ}
    {f : Fin m → ProjTorus ι → ℝ} (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf0 : ∀ i x, 0 ≤ f i x) {g : (Fin m → ℝ) → ℝ}
    (hg_conv : ConvexOn ℝ (orthantNonneg (Fin m)) g)
    (hg_strict : StrictMonoOn g (orthantNonneg (Fin m)))
    (hf_strict : ∃ i₀ : Fin m, StrictConvexOn ℝ Set.univ (f i₀)) :
    StrictConvexOn ℝ Set.univ (locationObj f g) := by
  obtain ⟨i₀, hi₀⟩ := hf_strict
  refine strictConvexOn_locationObj_of_exists_strict_combo hf_conv hf0 hg_conv hg_strict ?_
  intro x y hxy a b ha hb hab
  exact ⟨i₀, by simpa [smul_eq_mul] using hi₀.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab⟩

/-- **Lemma `\label{lem:unique-sol}` (case b)**:
If `g` is convex and strictly monotone on `orthantNonneg (Fin m)`, each `f i x = γ i (x - v i)`
for a strict gauge `γ i` on `ProjTorus ι`, and `v` is not collinear (`¬IsCollinearPoints v`),
then `locationObj f g` is strictly convex on `ProjTorus ι`. -/
theorem strictConvexOn_locationObj_of_strictGauge_not_collinear {ι : Type*} {m : ℕ}
    (v : Fin m → ProjTorus ι) {f : Fin m → ProjTorus ι → ℝ}
    {γ : Fin m → ProjTorus ι → ℝ} (hγ : ∀ i, Convex.IsStrictGauge (γ i))
    (hfγ : ∀ i x, f i x = γ i (x - v i))
    {g : (Fin m → ℝ) → ℝ} (hg_conv : ConvexOn ℝ (orthantNonneg (Fin m)) g)
    (hg_strict : StrictMonoOn g (orthantNonneg (Fin m)))
    (hv_not_col : ¬IsCollinearPoints v) :
    StrictConvexOn ℝ Set.univ (locationObj f g) := by
  have hsub_combo : ∀ {a b : ℝ} (_ : a + b = 1) (x y w : ProjTorus ι),
      (a • x + b • y) - w = a • (x - w) + b • (y - w) := by
    intro a b hab x y w
    calc
      (a • x + b • y) - w = (a • x + b • y) - (a + b) • w := by rw [hab, one_smul]
      _ = a • (x - w) + b • (y - w) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := by
    intro i
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [hfγ i, hfγ i, hfγ i, hsub_combo hab]
    simpa [smul_eq_mul] using (hγ i).isGauge.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hf0 : ∀ i x, 0 ≤ f i x := fun i x ↦ by
    rw [hfγ i]
    exact (hγ i).isGauge.nonneg _
  refine strictConvexOn_locationObj_of_exists_strict_combo hf_conv hf0 hg_conv hg_strict ?_
  intro x y hxy a b ha hb hab
  have hex : ∃ i₀ : Fin m, ¬∃ t : ℝ, v i₀ = x + t • (y - x) := by
    by_contra hall
    push Not at hall
    exact hv_not_col ⟨x, y - x, hall⟩
  obtain ⟨i₀, hi₀_not⟩ := hex
  have hxv_ne : x - v i₀ ≠ 0 := fun h0 ↦ hi₀_not ⟨0, by simp [sub_eq_zero.mp h0]⟩
  have hyv_ne : y - v i₀ ≠ 0 := fun h0 ↦ hi₀_not ⟨1, by simp [sub_eq_zero.mp h0]⟩
  have haxv_ne : a • (x - v i₀) ≠ 0 := smul_ne_zero ha.ne' hxv_ne
  have hbyv_ne : b • (y - v i₀) ≠ 0 := smul_ne_zero hb.ne' hyv_ne
  have hnot_ray : a • (x - v i₀) ∉ Convex.ray ({b • (y - v i₀)} : Set (ProjTorus ι)) := by
    intro hray
    obtain ⟨r, _, hEq⟩ := Convex.mem_ray_singleton_iff.mp hray
    have hcoeff_ne : a - r * b ≠ 0 := by
      intro hc0
      have harb : a = r * b := sub_eq_zero.mp hc0
      rw [smul_smul, ← harb] at hEq
      have hsub_eq : x - v i₀ = y - v i₀ := smul_right_injective (ProjTorus ι) ha.ne' hEq
      exact hxy (sub_left_inj.mp hsub_eq)
    have hlin : (a - r * b) • v i₀ = (a - r * b) • (x + (-(r * b) / (a - r * b)) • (y - x)) := by
      have h1 : a • x - a • v i₀ = (r * b) • y - (r * b) • v i₀ := by
        simpa [smul_sub, smul_smul] using hEq
      have h2 : a • v i₀ - (r * b) • v i₀ = a • x - (r * b) • y := by
        have h3 := congrArg (fun z : ProjTorus ι ↦ z + a • v i₀ - (r * b) • y) h1
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h3.symm
      rw [sub_smul, h2, smul_add, smul_smul, mul_div_cancel₀ _ hcoeff_ne, sub_smul]
      module
    exact hi₀_not ⟨-(r * b) / (a - r * b), smul_right_injective (ProjTorus ι) hcoeff_ne hlin⟩
  refine ⟨i₀, ?_⟩
  rw [hfγ i₀, hfγ i₀, hfγ i₀, hsub_combo hab]
  calc
    γ i₀ (a • (x - v i₀) + b • (y - v i₀))
        < γ i₀ (a • (x - v i₀)) + γ i₀ (b • (y - v i₀)) :=
          (hγ i₀).add_lt haxv_ne hbyv_ne hnot_ray
    _ = a * γ i₀ (x - v i₀) + b * γ i₀ (y - v i₀) := by
          rw [(hγ i₀).isGauge.posHom _ ha.le, (hγ i₀).isGauge.posHom _ hb.le]

/-- **Lemma `\label{lem:unique-sol}` (strict convexity)**:
Combines cases (a) and (b) of Lemma `\label{lem:unique-sol}`. -/
theorem strictConvexOn_locationObj {ι : Type*} {m : ℕ}
    (v : Fin m → ProjTorus ι) {f : Fin m → ProjTorus ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    {g : (Fin m → ℝ) → ℝ} (hg_conv : ConvexOn ℝ (orthantNonneg (Fin m)) g)
    (hg_strict : StrictMonoOn g (orthantNonneg (Fin m)))
    (hcond : (∃ i₀ : Fin m, StrictConvexOn ℝ Set.univ (f i₀)) ∨
      (∃ γ : Fin m → ProjTorus ι → ℝ,
        (∀ i, Convex.IsStrictGauge (γ i)) ∧
        (∀ i x, f i x = γ i (x - v i)) ∧
        ¬IsCollinearPoints v)) :
    StrictConvexOn ℝ Set.univ (locationObj f g) := by
  rcases hcond with hf_strict | ⟨γ, hγ, hfγ, hv_not_col⟩
  · exact strictConvexOn_locationObj_of_exists_strictConvex hf_conv hf0 hg_conv hg_strict hf_strict
  · exact strictConvexOn_locationObj_of_strictGauge_not_collinear v hγ hfγ hg_conv hg_strict
      hv_not_col

/-- Any strictly convex function on `Set.univ` has at most one global minimizer. -/
theorem subsingleton_isMinOn_of_strictConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} (hh : StrictConvexOn ℝ Set.univ h) :
    Set.Subsingleton {x : E | IsMinOn h Set.univ x} := by
  intro x hx y hy
  by_contra hxy
  have hmid_lt : h ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) < (2⁻¹ : ℝ) * h x + (2⁻¹ : ℝ) * h y := by
    simpa [smul_eq_mul] using hh.2 (Set.mem_univ x) (Set.mem_univ y) hxy
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hle_mid : h x ≤ h ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • y) := hx (Set.mem_univ _)
  have hy_eq : h y = h x := le_antisymm (hy (Set.mem_univ x)) (hx (Set.mem_univ y))
  linarith

/-- **Lemma `\label{lem:unique-sol}` (uniqueness of global minimizers)**:
Under the hypotheses of `strictConvexOn_locationObj`, the set of global minimizers of
`locationObj f g` is a subsingleton. -/
theorem subsingleton_isMinOn_locationObj {ι : Type*} {m : ℕ}
    (v : Fin m → ProjTorus ι) {f : Fin m → ProjTorus ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    {g : (Fin m → ℝ) → ℝ} (hg_conv : ConvexOn ℝ (orthantNonneg (Fin m)) g)
    (hg_strict : StrictMonoOn g (orthantNonneg (Fin m)))
    (hcond : (∃ i₀ : Fin m, StrictConvexOn ℝ Set.univ (f i₀)) ∨
      (∃ γ : Fin m → ProjTorus ι → ℝ,
        (∀ i, Convex.IsStrictGauge (γ i)) ∧
        (∀ i x, f i x = γ i (x - v i)) ∧
        ¬IsCollinearPoints v)) :
    Set.Subsingleton {x : ProjTorus ι | IsMinOn (locationObj f g) Set.univ x} :=
  subsingleton_isMinOn_of_strictConvexOn
    (strictConvexOn_locationObj v hf_conv hf0 hg_conv hg_strict hcond)

end Uniqueness

end Papers.arxiv_2307_04465
