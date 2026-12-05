module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blas Fernández, Marija Maksimović, Sanja
   Rukavina, "Characterizing bipartite distance-regularized graphs with vertices of eccentricity
   4", arXiv:2308.09011, https://arxiv.org/abs/2308.09011. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09011.DistanceRegularized

/-!
# Bipartite Intersection Parameters, Four-Cycle Identity, and $p^i_{2,i}$

This module formalizes the color-class intersection parameters and structural identities of
Section 2 of Fernández, Maksimović, and Rukavina (`arXiv:2308.09011`):

1. **Color-class parameters**: `eccentLeft` ($D$), `eccentRight` ($D'$), `bLeft` ($b_i$),
   `cLeft` ($c_i$), `bRight` ($b'_i$), and `cRight` ($c'_i$).
2. **Valency and eccentricity relations**: parity-alternating degree sums $c_i + b_i = b_0$ (even
   $i$) and $c_i + b_i = b'_0$ (odd $i$), $|D - D'| \le 1$, and equality of parameters when
   $b_0 = b'_0$ (Delorme, Lemma 1).
3. **Four-cycle and sphere-intersection counts**: the four-cycle relation
   $(b_0 - 1)(c'_2 - 1) = b_1(c_2 - 1)$ and the sphere-intersection count
   $p^i_{2,i}(Y) = |\Gamma_2(x) \cap \Gamma_i(z)|$ (**Lemma `\ref{pi2iY}`**).

## Main declarations

- `Papers.arxiv_2308_09011.eccentLeft`, `Papers.arxiv_2308_09011.eccentRight`
- `Papers.arxiv_2308_09011.bLeft`, `Papers.arxiv_2308_09011.cLeft`,
  `Papers.arxiv_2308_09011.bRight`, `Papers.arxiv_2308_09011.cRight`
- `Papers.arxiv_2308_09011.IsBipartiteDistanceRegularized.eccentLeft_sub_eccentRight_le_one`
- `Papers.arxiv_2308_09011.IsBipartiteDistanceRegularized.eq_params_of_deg_eq`
- `Papers.arxiv_2308_09011.IsBipartiteDistanceRegularized.four_cycle_param_eq`
- `Papers.arxiv_2308_09011.pTwoI`,
  `Papers.arxiv_2308_09011.IsBipartiteDistanceRegularized.ncard_distSphere_two_inter_eq_pTwoI`

## Source correspondence

- `1designs-2-3-3.tex`:
  - Section 2 text (lines 200–201): `eccentLeft`, `eccentRight`, `bLeft`, `cLeft`, `bRight`,
    `cRight`, `cLeft_add_bLeft_eq_bLeft_zero`, `cLeft_add_bLeft_eq_bRight_zero`,
    `eccentLeft_sub_eccentRight_le_one`, `eq_params_of_deg_eq`.
  - Lemma `\ref{pi2iY}`: `pTwoI`, `ncard_distSphere_two_inter_eq_pTwoI`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_09011

open SimpleGraph Finset

section ColorClassParameters

variable {V : Type*}

/-- Common eccentricity $D$ of vertices in the left color partition `Y` (or `0` if `Y = ∅`). -/
noncomputable def eccentLeft (G : SimpleGraph V) (Y _Y' : Set V) : ℕ :=
  by
    classical
    exact if h : Y.Nonempty then eccentVal G h.choose else 0

lemma eccentLeft_def (G : SimpleGraph V) (Y Y' : Set V) :
    eccentLeft G Y Y' = by
      classical
      exact if h : Y.Nonempty then eccentVal G h.choose else 0 := rfl

/-- Common eccentricity $D'$ of vertices in the right color partition `Y'` (or `0` if `Y' = ∅`). -/
noncomputable def eccentRight (G : SimpleGraph V) (_Y Y' : Set V) : ℕ :=
  by
    classical
    exact if h : Y'.Nonempty then eccentVal G h.choose else 0

/-- Common forward intersection number $b_i$ for vertices in `Y` (or `0` if `Y = ∅`). -/
noncomputable def bLeft (G : SimpleGraph V) (Y _Y' : Set V) (i : ℕ) : ℕ :=
  by
    classical
    exact if h : Y.Nonempty then bParam G h.choose i else 0

/-- Common backward intersection number $c_i$ for vertices in `Y` (or `0` if `Y = ∅`). -/
noncomputable def cLeft (G : SimpleGraph V) (Y _Y' : Set V) (i : ℕ) : ℕ :=
  by
    classical
    exact if h : Y.Nonempty then cParam G h.choose i else 0

/-- Common forward intersection number $b'_i$ for vertices in `Y'` (or `0` if `Y' = ∅`). -/
noncomputable def bRight (G : SimpleGraph V) (_Y Y' : Set V) (i : ℕ) : ℕ :=
  by
    classical
    exact if h : Y'.Nonempty then bParam G h.choose i else 0

/-- Common backward intersection number $c'_i$ for vertices in `Y'` (or `0` if `Y' = ∅`). -/
noncomputable def cRight (G : SimpleGraph V) (_Y Y' : Set V) (i : ℕ) : ℕ :=
  by
    classical
    exact if h : Y'.Nonempty then cParam G h.choose i else 0

/-- Intersection count $p^i_{2,i}(Y) = |\Gamma_2(x) \cap \Gamma_i(z)|$ from Lemma `\ref{pi2iY}`. -/
noncomputable def pTwoI (G : SimpleGraph V) (Y Y' : Set V) (i : ℕ) : ℕ :=
  if Even i then
    (bLeft G Y Y' i * (cLeft G Y Y' (i + 1) - 1) +
      cLeft G Y Y' i * (bLeft G Y Y' (i - 1) - 1)) / cLeft G Y Y' 2
  else
    (bRight G Y Y' i * (cRight G Y Y' (i + 1) - 1) +
      cRight G Y Y' i * (bRight G Y Y' (i - 1) - 1)) / cLeft G Y Y' 2

lemma eccentRight_eq_eccentLeft_swap (G : SimpleGraph V) (Y Y' : Set V) :
    eccentRight G Y Y' = eccentLeft G Y' Y := rfl

lemma bRight_eq_bLeft_swap (G : SimpleGraph V) (Y Y' : Set V) (i : ℕ) :
    bRight G Y Y' i = bLeft G Y' Y i := rfl

lemma cRight_eq_cLeft_swap (G : SimpleGraph V) (Y Y' : Set V) (i : ℕ) :
    cRight G Y Y' i = cLeft G Y' Y i := rfl

section SemiregularProps

variable {G : SimpleGraph V} {Y Y' : Set V}

lemma IsDistanceSemiregular.eccentLeft_eq (h : IsDistanceSemiregular G Y Y')
    {x : V} (hx : x ∈ Y) : eccentLeft G Y Y' = eccentVal G x := by
  unfold eccentLeft
  split_ifs with hne
  · exact h.2.2.2.1 hne.choose_spec hx
  · exact absurd ⟨x, hx⟩ hne

lemma IsDistanceSemiregular.bLeft_eq (h : IsDistanceSemiregular G Y Y')
    {x : V} (hx : x ∈ Y) (i : ℕ) : bLeft G Y Y' i = bParam G x i := by
  unfold bLeft
  split_ifs with hne
  · exact (h.2.2.2.2 hne.choose_spec hx i).1
  · exact absurd ⟨x, hx⟩ hne

lemma IsDistanceSemiregular.cLeft_eq (h : IsDistanceSemiregular G Y Y')
    {x : V} (hx : x ∈ Y) (i : ℕ) : cLeft G Y Y' i = cParam G x i := by
  unfold cLeft
  split_ifs with hne
  · exact (h.2.2.2.2 hne.choose_spec hx i).2
  · exact absurd ⟨x, hx⟩ hne

lemma IsDistanceSemiregular.eccentRight_eq (h : IsDistanceSemiregular G Y' Y)
    {y : V} (hy : y ∈ Y') : eccentRight G Y Y' = eccentVal G y :=
  IsDistanceSemiregular.eccentLeft_eq h hy

lemma IsDistanceSemiregular.bRight_eq (h : IsDistanceSemiregular G Y' Y)
    {y : V} (hy : y ∈ Y') (i : ℕ) : bRight G Y Y' i = bParam G y i :=
  IsDistanceSemiregular.bLeft_eq h hy i

lemma IsDistanceSemiregular.cRight_eq (h : IsDistanceSemiregular G Y' Y)
    {y : V} (hy : y ∈ Y') (i : ℕ) : cRight G Y Y' i = cParam G y i :=
  IsDistanceSemiregular.cLeft_eq h hy i

end SemiregularProps

section FiniteBipartite

variable [Finite V] {G : SimpleGraph V} {Y Y' : Set V}

lemma IsBipartiteDistanceRegularized.eccentLeft_eq
    (hG : IsBipartiteDistanceRegularized G Y Y') {x : V} (hx : x ∈ Y) :
    eccentLeft G Y Y' = eccentVal G x :=
  IsDistanceSemiregular.eccentLeft_eq hG.isDistanceSemiregular hx

lemma IsBipartiteDistanceRegularized.eccentRight_eq
    (hG : IsBipartiteDistanceRegularized G Y Y') {y : V} (hy : y ∈ Y') :
    eccentRight G Y Y' = eccentVal G y :=
  IsDistanceSemiregular.eccentRight_eq hG.symm.isDistanceSemiregular hy

lemma IsBipartiteDistanceRegularized.bLeft_eq
    (hG : IsBipartiteDistanceRegularized G Y Y') {x : V} (hx : x ∈ Y) (i : ℕ) :
    bLeft G Y Y' i = bParam G x i :=
  IsDistanceSemiregular.bLeft_eq hG.isDistanceSemiregular hx i

lemma IsBipartiteDistanceRegularized.cLeft_eq
    (hG : IsBipartiteDistanceRegularized G Y Y') {x : V} (hx : x ∈ Y) (i : ℕ) :
    cLeft G Y Y' i = cParam G x i :=
  IsDistanceSemiregular.cLeft_eq hG.isDistanceSemiregular hx i

lemma IsBipartiteDistanceRegularized.bRight_eq
    (hG : IsBipartiteDistanceRegularized G Y Y') {y : V} (hy : y ∈ Y') (i : ℕ) :
    bRight G Y Y' i = bParam G y i :=
  IsDistanceSemiregular.bRight_eq hG.symm.isDistanceSemiregular hy i

lemma IsBipartiteDistanceRegularized.cRight_eq
    (hG : IsBipartiteDistanceRegularized G Y Y') {y : V} (hy : y ∈ Y') (i : ℕ) :
    cRight G Y Y' i = cParam G y i :=
  IsDistanceSemiregular.cRight_eq hG.symm.isDistanceSemiregular hy i

lemma IsBipartiteDistanceRegularized.cLeft_zero
    (hG : IsBipartiteDistanceRegularized G Y Y') : cLeft G Y Y' 0 = 0 := by
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  rw [hG.cLeft_eq hx, IsDistanceRegularizedAt.cParam_zero]

lemma IsBipartiteDistanceRegularized.cRight_zero
    (hG : IsBipartiteDistanceRegularized G Y Y') : cRight G Y Y' 0 = 0 :=
  hG.symm.cLeft_zero

lemma IsBipartiteDistanceRegularized.cLeft_one
    (hG : IsBipartiteDistanceRegularized G Y Y') (hD : 1 ≤ eccentLeft G Y Y') :
    cLeft G Y Y' 1 = 1 := by
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  rw [hG.cLeft_eq hx]
  exact (hG.2.2 x).cParam_one (hG.eccentLeft_eq hx ▸ hD)

lemma IsBipartiteDistanceRegularized.cRight_one
    (hG : IsBipartiteDistanceRegularized G Y Y') (hD : 1 ≤ eccentRight G Y Y') :
    cRight G Y Y' 1 = 1 :=
  hG.symm.cLeft_one hD

lemma IsBipartiteDistanceRegularized.bLeft_self
    (hG : IsBipartiteDistanceRegularized G Y Y') :
    bLeft G Y Y' (eccentLeft G Y Y') = 0 := by
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  rw [hG.eccentLeft_eq hx, hG.bLeft_eq hx]
  exact (hG.2.2 x).bParam_self

lemma IsBipartiteDistanceRegularized.bRight_self
    (hG : IsBipartiteDistanceRegularized G Y Y') :
    bRight G Y Y' (eccentRight G Y Y') = 0 :=
  hG.symm.bLeft_self

lemma IsBipartiteDistanceRegularized.pos_bLeft
    (hG : IsBipartiteDistanceRegularized G Y Y') {i : ℕ} (hi : i < eccentLeft G Y Y') :
    0 < bLeft G Y Y' i := by
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  rw [hG.bLeft_eq hx]
  exact (hG.2.2 x).pos_bParam (hG.eccentLeft_eq hx ▸ hi)

lemma IsBipartiteDistanceRegularized.pos_cLeft
    (hG : IsBipartiteDistanceRegularized G Y Y') {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ eccentLeft G Y Y') :
    0 < cLeft G Y Y' i := by
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  rw [hG.cLeft_eq hx]
  exact (hG.2.2 x).pos_cParam hi1 (hG.eccentLeft_eq hx ▸ hi2)

lemma IsBipartiteDistanceRegularized.pos_bRight
    (hG : IsBipartiteDistanceRegularized G Y Y') {i : ℕ} (hi : i < eccentRight G Y Y') :
    0 < bRight G Y Y' i :=
  hG.symm.pos_bLeft hi

lemma IsBipartiteDistanceRegularized.pos_cRight
    (hG : IsBipartiteDistanceRegularized G Y Y') {i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ eccentRight G Y Y') :
    0 < cRight G Y Y' i :=
  hG.symm.pos_cLeft hi1 hi2

/-- For every `x ∈ Y`, its valency `(G.neighborSet x).ncard` equals `bLeft G Y Y' 0`. -/
lemma IsBipartiteDistanceRegularized.ncard_neighborSet_eq_bLeft_zero
    (hG : IsBipartiteDistanceRegularized G Y Y') {x : V} (hx : x ∈ Y) :
    (G.neighborSet x).ncard = bLeft G Y Y' 0 := by
  rw [hG.bLeft_eq hx, (hG.2.2 x).bParam_zero]

/-- For every `y ∈ Y'`, its valency `(G.neighborSet y).ncard` equals `bRight G Y Y' 0`. -/
lemma IsBipartiteDistanceRegularized.ncard_neighborSet_eq_bRight_zero
    (hG : IsBipartiteDistanceRegularized G Y Y') {y : V} (hy : y ∈ Y') :
    (G.neighborSet y).ncard = bRight G Y Y' 0 :=
  hG.symm.ncard_neighborSet_eq_bLeft_zero hy

/-- For even `i ≤ D`, `cLeft G Y Y' i + bLeft G Y Y' i = bLeft G Y Y' 0`. -/
lemma IsBipartiteDistanceRegularized.cLeft_add_bLeft_eq_bLeft_zero
    (hG : IsBipartiteDistanceRegularized G Y Y') {i : ℕ}
    (hi : i ≤ eccentLeft G Y Y') (hev : Even i) :
    cLeft G Y Y' i + bLeft G Y Y' i = bLeft G Y Y' 0 := by
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [hG.cLeft_zero, zero_add]
  · obtain ⟨y, hy⟩ := (hG.2.2 x).exists_dist_eq (hG.eccentLeft_eq hx ▸ hi)
    have hy_in : y ∈ Y := by
      have hev' := (hG.1.even_dist_iff hG.2.1 x y).mp
        ((hG.2.1.mem_distSphere_iff.mp hy).symm ▸ hev)
      exact hev'.mp hx
    rw [hG.cLeft_eq hx, hG.bLeft_eq hx,
      ← hG.1.ncard_neighborSet_eq_cParam_add_bParam (hG.2.2 x) hipos
        (hG.eccentLeft_eq hx ▸ hi) hy,
      hG.ncard_neighborSet_eq_bLeft_zero hy_in]

/-- For odd `i ≤ D`, `cLeft G Y Y' i + bLeft G Y Y' i = bRight G Y Y' 0`. -/
lemma IsBipartiteDistanceRegularized.cLeft_add_bLeft_eq_bRight_zero
    (hG : IsBipartiteDistanceRegularized G Y Y') {i : ℕ}
    (hi : i ≤ eccentLeft G Y Y') (hodd : Odd i) :
    cLeft G Y Y' i + bLeft G Y Y' i = bRight G Y Y' 0 := by
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  have hipos : 1 ≤ i := by obtain ⟨k, rfl⟩ := hodd; omega
  obtain ⟨y, hy⟩ := (hG.2.2 x).exists_dist_eq (hG.eccentLeft_eq hx ▸ hi)
  have hy_not_in : y ∉ Y := by
    intro hyY
    have hev : Even (G.dist x y) := (hG.1.even_dist_iff hG.2.1 x y).mpr ⟨fun _ ↦ hyY, fun _ ↦ hx⟩
    rw [hG.2.1.mem_distSphere_iff.mp hy] at hev
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  have hy_in : y ∈ Y' := (hG.1.mem_or_mem y).resolve_left hy_not_in
  rw [hG.cLeft_eq hx, hG.bLeft_eq hx,
    ← hG.1.ncard_neighborSet_eq_cParam_add_bParam (hG.2.2 x) hipos
      (hG.eccentLeft_eq hx ▸ hi) hy,
    hG.ncard_neighborSet_eq_bRight_zero hy_in]

/-- `|D - D'| ≤ 1` in any bipartite distance-regularized graph. -/
lemma IsBipartiteDistanceRegularized.eccentLeft_sub_eccentRight_le_one
    (hG : IsBipartiteDistanceRegularized G Y Y') :
    eccentLeft G Y Y' ≤ eccentRight G Y Y' + 1 ∧
      eccentRight G Y Y' ≤ eccentLeft G Y Y' + 1 := by
  have hle : ∀ {A B : Set V}, IsBipartiteDistanceRegularized G A B →
      eccentLeft G A B ≤ eccentRight G A B + 1 := by
    intro A B hAB
    obtain ⟨x, hx⟩ := hAB.1.2.2.1
    obtain ⟨z, hz⟩ := (hAB.2.2 x).exists_dist_eq le_rfl
    rw [hAB.2.1.mem_distSphere_iff] at hz
    rcases Nat.eq_zero_or_pos (eccentLeft G A B) with h0 | hpos
    · omega
    · obtain ⟨q, hq⟩ := hAB.2.1.exists_walk_length_eq_dist x z
      cases q with
      | nil =>
        simp only [Walk.length_nil] at hq
        rw [← hq, ← hAB.eccentLeft_eq hx] at hz
        omega
      | @cons _ y' _ hxy' r =>
        have hy'B : y' ∈ B := hAB.1.mem_right_of_mem_left_of_adj hx hxy'
        have hy'z : G.dist y' z ≤ eccentRight G A B :=
          hAB.eccentRight_eq hy'B ▸ (hAB.2.2 y').dist_le_eccentVal z
        have htri' : G.dist x z ≤ G.dist x y' + G.dist y' z := hAB.2.1.dist_triangle
        have hxy'_eq : G.dist x y' = 1 := dist_eq_one_iff_adj.mpr hxy'
        rw [hAB.eccentLeft_eq hx, ← hz]
        omega
  exact ⟨hle hG, hle hG.symm⟩

/-- If `D ≥ 3`, then `D' ≥ 3` (since `D' = 2` implies `D ≤ 2`). -/
lemma IsBipartiteDistanceRegularized.three_le_eccentRight_of_three_le_eccentLeft
    (hG : IsBipartiteDistanceRegularized G Y Y') (hD : 3 ≤ eccentLeft G Y Y') :
    3 ≤ eccentRight G Y Y' := by
  have hdiff := hG.eccentLeft_sub_eccentRight_le_one
  by_cases hD2 : eccentRight G Y Y' = 2
  · obtain ⟨x, hx⟩ := hG.1.2.2.1
    have hx_val : 3 ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; exact hD
    obtain ⟨z, hz⟩ := (hG.2.2 x).exists_dist_eq hx_val
    rw [hG.2.1.mem_distSphere_iff] at hz
    have hzY' : z ∈ Y' := by
      have hne : ¬ (x ∈ Y ↔ z ∈ Y) := by
        rw [← hG.1.even_dist_iff hG.2.1 x z, hz]
        decide
      have hz_not_Y : z ∉ Y := fun hzY ↦ hne ⟨fun _ ↦ hzY, fun _ ↦ hx⟩
      exact (hG.1.mem_or_mem z).resolve_left hz_not_Y
    have hzx : G.dist z x ≤ 2 := by
      have := (hG.2.2 z).dist_le_eccentVal x
      rw [← hG.eccentRight_eq hzY', hD2] at this
      exact this
    rw [dist_comm] at hzx
    omega
  · omega

/-- Delorme (`\cite[Lemma 1]{DC}`): if `bLeft G Y Y' 0 = bRight G Y Y' 0` (`k = k'`), then `D = D'`
and the intersection numbers of `Y` and `Y'` coincide at every index. -/
lemma IsBipartiteDistanceRegularized.eq_params_of_deg_eq
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hdeg : bLeft G Y Y' 0 = bRight G Y Y' 0) :
    eccentLeft G Y Y' = eccentRight G Y Y' ∧
      (∀ i : ℕ, bLeft G Y Y' i = bRight G Y Y' i) ∧
      (∀ i : ℕ, cLeft G Y Y' i = cRight G Y Y' i) := by
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  have hx0 : 0 < (G.neighborSet x).ncard := by
    rw [hG.ncard_neighborSet_eq_bLeft_zero hx]
    by_cases hD0 : eccentLeft G Y Y' = 0
    · obtain ⟨z, hz⟩ := hG.1.2.2.2
      have hxz : G.dist x z = 0 := by
        have := (hG.2.2 x).dist_le_eccentVal z
        rw [← hG.eccentLeft_eq hx, hD0] at this; omega
      have heq := hG.2.1.dist_eq_zero_iff.mp hxz
      exact absurd hz (heq ▸ hG.1.notMem_right_of_mem_left hx)
    · exact hG.pos_bLeft (by omega)
  obtain ⟨y₀, hxy₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp hx0
  have hy₀ : y₀ ∈ Y' := hG.1.mem_right_of_mem_left_of_adj hx hxy₀
  have hx_reg := hG.2.2 x
  have hy_reg := hG.2.2 y₀
  have hsum_x : ∀ {i : ℕ}, 1 ≤ i → i ≤ eccentVal G x →
      cParam G x i + bParam G x i = (G.neighborSet x).ncard := by
    intro i hi1 hi2
    obtain ⟨w, hw⟩ := hx_reg.exists_dist_eq hi2
    rw [← hG.1.ncard_neighborSet_eq_cParam_add_bParam hx_reg hi1 hi2 hw]
    rcases hG.1.mem_or_mem w with hwY | hwY'
    · rw [hG.ncard_neighborSet_eq_bLeft_zero hwY, hG.ncard_neighborSet_eq_bLeft_zero hx]
    · rw [hG.ncard_neighborSet_eq_bRight_zero hwY', hG.ncard_neighborSet_eq_bLeft_zero hx, hdeg]
  have hsum_y : ∀ {i : ℕ}, 1 ≤ i → i ≤ eccentVal G y₀ →
      cParam G y₀ i + bParam G y₀ i = (G.neighborSet x).ncard := by
    intro i hi1 hi2
    obtain ⟨w, hw⟩ := hy_reg.exists_dist_eq hi2
    rw [← hG.1.ncard_neighborSet_eq_cParam_add_bParam hy_reg hi1 hi2 hw]
    rcases hG.1.mem_or_mem w with hwY | hwY'
    · rw [hG.ncard_neighborSet_eq_bLeft_zero hwY, hG.ncard_neighborSet_eq_bLeft_zero hx]
    · rw [hG.ncard_neighborSet_eq_bRight_zero hwY', hG.ncard_neighborSet_eq_bLeft_zero hx, hdeg]
  have hdc_A : ∀ i : ℕ,
      (G.distSphere x (i + 1) ∩ G.distSphere y₀ i).ncard * bParam G x (i + 1) =
        (G.distSphere x (i + 2) ∩ G.distSphere y₀ (i + 1)).ncard * cParam G y₀ (i + 1) := by
    intro i
    simpa only [Set.inter_comm] using hG.doubleCount_adj_spheres hxy₀.symm i
  have hind : ∀ i : ℕ,
      (G.distSphere x (i + 1) ∩ G.distSphere y₀ i).ncard =
        (G.distSphere x i ∩ G.distSphere y₀ (i + 1)).ncard ∧
      bParam G x i = bParam G y₀ i ∧
      cParam G x i = cParam G y₀ i ∧
      (G.distSphere x i).ncard = (G.distSphere y₀ i).ncard := by
    intro i
    induction i with
    | zero =>
      have hA0 : (G.distSphere x 1 ∩ G.distSphere y₀ 0).ncard = 1 := by
        have hsub : G.distSphere x 1 ∩ G.distSphere y₀ 0 = {y₀} := by
          ext z; simp [distSphere_zero, distSphere_one, hxy₀]
        rw [hsub, Set.ncard_singleton]
      have hB0 : (G.distSphere x 0 ∩ G.distSphere y₀ 1).ncard = 1 := by
        have hsub : G.distSphere x 0 ∩ G.distSphere y₀ 1 = {x} := by
          ext z; simp [distSphere_zero, distSphere_one, hxy₀.symm]
        rw [hsub, Set.ncard_singleton]
      refine ⟨hA0.trans hB0.symm, ?_, ?_, by simp⟩
      · rw [hx_reg.bParam_zero, hy_reg.bParam_zero,
          hG.ncard_neighborSet_eq_bLeft_zero hx, hG.ncard_neighborSet_eq_bRight_zero hy₀, hdeg]
      · rw [IsDistanceRegularizedAt.cParam_zero, IsDistanceRegularizedAt.cParam_zero]
    | succ i ih =>
      obtain ⟨ihAB, ihb, ihc, ihsph⟩ := ih
      by_cases hi1 : i < eccentVal G x
      · have hb_pos : 0 < bParam G y₀ i := ihb ▸ hx_reg.pos_bParam hi1
        have hi2 : i < eccentVal G y₀ := by
          by_contra! hge
          rcases eq_or_lt_of_le hge with heq | hlt
          · rw [← heq, hy_reg.bParam_self] at hb_pos; omega
          · rw [hy_reg.bParam_eq_zero_of_lt hlt] at hb_pos; omega
        have hcx_pos := hx_reg.pos_cParam (by omega : 1 ≤ i + 1) (Nat.succ_le_of_lt hi1)
        have hcy_pos := hy_reg.pos_cParam (by omega : 1 ≤ i + 1) (Nat.succ_le_of_lt hi2)
        have hsum1 := hsum_x (by omega : 1 ≤ i + 1) (Nat.succ_le_of_lt hi1)
        have hsum2 := hsum_y (by omega : 1 ≤ i + 1) (Nat.succ_le_of_lt hi2)
        have hrec₁ := hx_reg.ncard_distSphere_succ_mul_cParam hi1
        have hrec₂ := hy_reg.ncard_distSphere_succ_mul_cParam hi2
        have hsp1 := hG.ncard_distSphere_split_adj hxy₀ i
        have hsp2 := hG.ncard_distSphere_split_adj hxy₀.symm i
        simp only [Set.inter_comm] at hsp2
        have hdB := hG.doubleCount_adj_spheres hxy₀ i
        have hdA := hdc_A i
        let Aᵢ := (G.distSphere x (i + 1) ∩ G.distSphere y₀ i).ncard
        let Bᵢ := (G.distSphere x i ∩ G.distSphere y₀ (i + 1)).ncard
        let Aₛ := (G.distSphere x (i + 2) ∩ G.distSphere y₀ (i + 1)).ncard
        let Bₛ := (G.distSphere x (i + 1) ∩ G.distSphere y₀ (i + 2)).ncard
        have hc_eq : cParam G x (i + 1) = cParam G y₀ (i + 1) := by
          by_cases hB0 : Bᵢ = 0
          · have hA0 : Aᵢ = 0 := ihAB.trans hB0
            have hBs0 : Bₛ = 0 := by
              have hmul : Bₛ * cParam G x (i + 1) = 0 := by
                simpa [Bᵢ, Bₛ, hB0] using hdB.symm
              exact (Nat.mul_eq_zero.mp hmul).resolve_right hcx_pos.ne'
            have hsph0 : (G.distSphere x (i + 1)).ncard = 0 := by
              change (G.distSphere x (i + 1)).ncard = Aᵢ + Bₛ at hsp1
              omega
            rw [hsph0, zero_mul] at hrec₁
            have hbx0 := hx_reg.pos_bParam hi1
            have hsph_xi_pos : 0 < (G.distSphere x i).ncard := by
              obtain ⟨z, hz⟩ := hx_reg.exists_dist_eq hi1.le
              exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨z, hz⟩
            exact absurd hrec₁.symm (Nat.mul_ne_zero hsph_xi_pos.ne' hbx0.ne')
          · have hprod_sph : (G.distSphere x (i + 1)).ncard * cParam G x (i + 1) =
                (G.distSphere y₀ (i + 1)).ncard * cParam G y₀ (i + 1) := by
              rw [hrec₁, hrec₂, ihsph, ihb]
            have hmul1 : (Aᵢ + Bₛ) * cParam G x (i + 1) = (Bᵢ + Aₛ) * cParam G y₀ (i + 1) := by
              simpa [Aᵢ, Bᵢ, Aₛ, Bₛ, hsp1, hsp2] using hprod_sph
            have hmul2 : Bᵢ * (cParam G x (i + 1) + bParam G y₀ (i + 1)) =
                Bᵢ * (cParam G y₀ (i + 1) + bParam G x (i + 1)) := by
              have h1 : (Aᵢ + Bₛ) * cParam G x (i + 1) =
                  Bᵢ * (cParam G x (i + 1) + bParam G y₀ (i + 1)) := by
                calc (Aᵢ + Bₛ) * cParam G x (i + 1)
                    = Aᵢ * cParam G x (i + 1) + Bₛ * cParam G x (i + 1) := Nat.add_mul _ _ _
                  _ = Bᵢ * cParam G x (i + 1) + Bᵢ * bParam G y₀ (i + 1) := by
                    dsimp only [Aᵢ, Bᵢ, Bₛ]
                    rw [ihAB]
                    exact congrArg ((G.distSphere x i ∩ G.distSphere y₀ (i + 1)).ncard *
                      cParam G x (i + 1) + ·) hdB.symm
                  _ = Bᵢ * (cParam G x (i + 1) + bParam G y₀ (i + 1)) := (Nat.mul_add _ _ _).symm
              have h2 : (Bᵢ + Aₛ) * cParam G y₀ (i + 1) =
                  Bᵢ * (cParam G y₀ (i + 1) + bParam G x (i + 1)) := by
                calc (Bᵢ + Aₛ) * cParam G y₀ (i + 1)
                    = Bᵢ * cParam G y₀ (i + 1) + Aₛ * cParam G y₀ (i + 1) := Nat.add_mul _ _ _
                  _ = Bᵢ * cParam G y₀ (i + 1) + Bᵢ * bParam G x (i + 1) := by
                    dsimp only [Bᵢ, Aₛ]
                    rw [← ihAB]
                    exact congrArg ((G.distSphere x (i + 1) ∩ G.distSphere y₀ i).ncard *
                      cParam G y₀ (i + 1) + ·) hdA.symm
                  _ = Bᵢ * (cParam G y₀ (i + 1) + bParam G x (i + 1)) := (Nat.mul_add _ _ _).symm
              rw [← h1, ← h2, hmul1]
            have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hB0) hmul2
            omega
        have hb_eq : bParam G x (i + 1) = bParam G y₀ (i + 1) := by omega
        have hsph_eq : (G.distSphere x (i + 1)).ncard = (G.distSphere y₀ (i + 1)).ncard := by
          rw [← hc_eq, ← ihsph, ← ihb] at hrec₂
          exact Nat.eq_of_mul_eq_mul_right hcx_pos (hrec₁.trans hrec₂.symm)
        have hAB_succ : Aₛ = Bₛ := by
          change (G.distSphere x (i + 1)).ncard = Aᵢ + Bₛ at hsp1
          change (G.distSphere y₀ (i + 1)).ncard = Bᵢ + Aₛ at hsp2
          omega
        exact ⟨hAB_succ, hb_eq, hc_eq, hsph_eq⟩
      · have hi2 : eccentVal G y₀ ≤ i := by
          by_contra! hlt
          have hb_pos := ihb.symm ▸ hy_reg.pos_bParam hlt
          rcases eq_or_lt_of_le (Nat.not_lt.mp hi1) with heq | hlt'
          · rw [← heq, hx_reg.bParam_self] at hb_pos; omega
          · rw [hx_reg.bParam_eq_zero_of_lt hlt'] at hb_pos; omega
        have hemp_x : G.distSphere x (i + 1) = ∅ := by
          ext z; simp only [hx_reg.1.mem_distSphere_iff, Set.mem_empty_iff_false, iff_false]
          intro hz; have := hx_reg.dist_le_eccentVal z; omega
        have hemp_y : G.distSphere y₀ (i + 1) = ∅ := by
          ext z; simp only [hy_reg.1.mem_distSphere_iff, Set.mem_empty_iff_false, iff_false]
          intro hz; have := hy_reg.dist_le_eccentVal z; omega
        have hemp_x2 : G.distSphere x (i + 2) = ∅ := by
          ext z; simp only [hx_reg.1.mem_distSphere_iff, Set.mem_empty_iff_false, iff_false]
          intro hz; have := hx_reg.dist_le_eccentVal z; omega
        have hemp_y2 : G.distSphere y₀ (i + 2) = ∅ := by
          ext z; simp only [hy_reg.1.mem_distSphere_iff, Set.mem_empty_iff_false, iff_false]
          intro hz; have := hy_reg.dist_le_eccentVal z; omega
        refine ⟨?_, ?_, ?_, by rw [hemp_x, hemp_y]⟩
        · simp [hemp_x, hemp_y, hemp_x2, hemp_y2]
        · rw [hx_reg.bParam_eq_zero_of_lt (by omega), hy_reg.bParam_eq_zero_of_lt (by omega)]
        · rw [hx_reg.cParam_eq_zero_of_lt (by omega), hy_reg.cParam_eq_zero_of_lt (by omega)]
  have hb_all : ∀ i : ℕ, bLeft G Y Y' i = bRight G Y Y' i := fun i ↦ by
    rw [hG.bLeft_eq hx, hG.bRight_eq hy₀]; exact (hind i).2.1
  have hc_all : ∀ i : ℕ, cLeft G Y Y' i = cRight G Y Y' i := fun i ↦ by
    rw [hG.cLeft_eq hx, hG.cRight_eq hy₀]; exact (hind i).2.2.1
  refine ⟨?_, hb_all, hc_all⟩
  rw [hG.eccentLeft_eq hx, hG.eccentRight_eq hy₀]
  exact hx_reg.eccentVal_eq_of_params_eq hy_reg (fun i ↦ (hind i).2.1) (fun i ↦ (hind i).2.2.1)

/-- Four-cycle parameter relation `(b_0 - 1)(c'_2 - 1) = b_1(c_2 - 1)` when `D ≥ 2`. -/
lemma IsBipartiteDistanceRegularized.four_cycle_param_eq
    (hG : IsBipartiteDistanceRegularized G Y Y') (hD : 2 ≤ eccentLeft G Y Y') :
    (bLeft G Y Y' 0 - 1) * (cRight G Y Y' 2 - 1) =
      bLeft G Y Y' 1 * (cLeft G Y Y' 2 - 1) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  have hx_reg := hG.2.2 x
  have h1x : 1 ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; omega
  have h2x : 2 ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; omega
  obtain ⟨y, hy_sph⟩ := hx_reg.exists_dist_eq h1x
  have hxy : G.Adj x y := dist_eq_one_iff_adj.mp (hG.2.1.mem_distSphere_iff.mp hy_sph)
  have hy : y ∈ Y' := hG.1.mem_right_of_mem_left_of_adj hx hxy
  have hy_reg := hG.2.2 y
  let Nx : Finset V := (G.neighborSet x \ {y}).toFinset
  let Ny : Finset V := (G.neighborSet y \ {x}).toFinset
  have hNx_card : Nx.card = bLeft G Y Y' 0 - 1 := by
    dsimp only [Nx]
    rw [← Set.ncard_eq_toFinset_card', Set.ncard_sdiff (Set.singleton_subset_iff.mpr hxy),
      Set.ncard_singleton, hG.ncard_neighborSet_eq_bLeft_zero hx]
  have hNy_card : Ny.card = bLeft G Y Y' 1 := by
    have hb1 : bLeft G Y Y' 1 = bRight G Y Y' 0 - 1 := by
      have hodd := hG.cLeft_add_bLeft_eq_bRight_zero (by omega : 1 ≤ eccentLeft G Y Y')
        (by decide : Odd 1)
      rw [hG.cLeft_one (by omega : 1 ≤ eccentLeft G Y Y')] at hodd
      omega
    dsimp only [Ny]
    rw [hb1, ← Set.ncard_eq_toFinset_card', Set.ncard_sdiff (Set.singleton_subset_iff.mpr hxy.symm),
      Set.ncard_singleton, hG.ncard_neighborSet_eq_bRight_zero hy]
  have hsum_x : ∀ u ∈ Nx, cRight G Y Y' 2 - 1 = #(Ny.filter fun w ↦ G.Adj u w) := by
    intro u hu
    have hu' : G.Adj x u ∧ u ≠ y := by simpa [Nx] using hu
    have hyu : G.dist y u = 2 := by
      have htri : G.dist y u ≤ G.dist y x + G.dist x u := hG.2.1.dist_triangle
      have hyx_d : G.dist y x = 1 := dist_eq_one_iff_adj.mpr hxy.symm
      have hxu_d : G.dist x u = 1 := dist_eq_one_iff_adj.mpr hu'.1
      have huY' : u ∈ Y' := hG.1.mem_right_of_mem_left_of_adj hx hu'.1
      have hne : G.dist y u ≠ 1 := fun h1 ↦
        hG.1.notMem_left_of_mem_right hy
          (hG.1.mem_left_of_mem_right_of_adj huY' (dist_eq_one_iff_adj.mp h1).symm)
      have hne0 : G.dist y u ≠ 0 := fun h0 ↦ hu'.2 (hG.2.1.dist_eq_zero_iff.mp h0).symm
      omega
    have h2y : 2 ≤ eccentVal G y := hyu ▸ hy_reg.dist_le_eccentVal u
    have hc2y : cRight G Y Y' 2 = (G.neighborSet u ∩ G.distSphere y 1).ncard := by
      rw [hG.cRight_eq hy, hy_reg.cParam_eq h2y (hG.2.1.mem_distSphere_iff.mpr hyu),
        neighborSphereCount_def]
    have hx_mem : x ∈ G.neighborSet u ∩ G.distSphere y 1 :=
      ⟨hu'.1.symm, by simp [distSphere_one, hxy.symm]⟩
    have hset : ((G.neighborSet u ∩ G.distSphere y 1) \ {x}) =
        (Ny.filter fun w ↦ G.Adj u w : Set V) := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_neighborSet, distSphere_one,
        Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, Ny, Set.mem_toFinset]
      tauto
    have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem)
    rw [Set.ncard_singleton] at hsdiff
    rw [hc2y, ← hsdiff, hset, Set.ncard_coe_finset]
  have hsum_y : ∀ w ∈ Ny, cLeft G Y Y' 2 - 1 = #(Nx.filter fun u ↦ G.Adj u w) := by
    intro w hw
    have hw' : G.Adj y w ∧ w ≠ x := by simpa [Ny] using hw
    have hxw : G.dist x w = 2 := by
      have htri : G.dist x w ≤ G.dist x y + G.dist y w := hG.2.1.dist_triangle
      have hxy_d : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
      have hyw_d : G.dist y w = 1 := dist_eq_one_iff_adj.mpr hw'.1
      have hwY : w ∈ Y := hG.1.mem_left_of_mem_right_of_adj hy hw'.1
      have hne : G.dist x w ≠ 1 := fun h1 ↦
        hG.1.notMem_right_of_mem_left hx
          (hG.1.mem_right_of_mem_left_of_adj hwY (dist_eq_one_iff_adj.mp h1).symm)
      have hne0 : G.dist x w ≠ 0 := fun h0 ↦ hw'.2 (hG.2.1.dist_eq_zero_iff.mp h0).symm
      omega
    have hc2x : cLeft G Y Y' 2 = (G.neighborSet w ∩ G.distSphere x 1).ncard := by
      rw [hG.cLeft_eq hx, hx_reg.cParam_eq h2x (hG.2.1.mem_distSphere_iff.mpr hxw),
        neighborSphereCount_def]
    have hy_mem : y ∈ G.neighborSet w ∩ G.distSphere x 1 :=
      ⟨hw'.1.symm, by simp [distSphere_one, hxy]⟩
    have hset : ((G.neighborSet w ∩ G.distSphere x 1) \ {y}) =
        (Nx.filter fun u ↦ G.Adj u w : Set V) := by
      ext u
      simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_neighborSet, distSphere_one,
        Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, Nx, Set.mem_toFinset,
        adj_comm]
      tauto
    have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hy_mem)
    rw [Set.ncard_singleton] at hsdiff
    rw [hc2x, ← hsdiff, hset, Set.ncard_coe_finset]
  calc
    (bLeft G Y Y' 0 - 1) * (cRight G Y Y' 2 - 1)
        = Nx.card * (cRight G Y Y' 2 - 1) := by rw [hNx_card]
    _ = ∑ u ∈ Nx, (cRight G Y Y' 2 - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ u ∈ Nx, #(Ny.filter fun w ↦ G.Adj u w) := Finset.sum_congr rfl hsum_x
    _ = ∑ w ∈ Ny, #(Nx.filter fun u ↦ G.Adj u w) := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    _ = ∑ w ∈ Ny, (cLeft G Y Y' 2 - 1) := (Finset.sum_congr rfl hsum_y).symm
    _ = Ny.card * (cLeft G Y Y' 2 - 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = bLeft G Y Y' 1 * (cLeft G Y Y' 2 - 1) := by rw [hNy_card]

/-- **Lemma `\ref{pi2iY}`**: In a `(Y, Y')`-bipartite distance-regularized graph with `D ≥ 3`,
for every `2 ≤ i ≤ D - 1`, `x ∈ Y`, and `z ∈ G.distSphere x i`, the intersection cardinality
`(G.distSphere x 2 ∩ G.distSphere z i).ncard` equals `pTwoI G Y Y' i`. -/
theorem IsBipartiteDistanceRegularized.ncard_distSphere_two_inter_eq_pTwoI
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y') {i : ℕ} (hi1 : 2 ≤ i) (_hi2 : i ≤ eccentLeft G Y Y' - 1)
    {x z : V} (hx : x ∈ Y) (hz : z ∈ G.distSphere x i) :
    (G.distSphere x 2 ∩ G.distSphere z i).ncard = pTwoI G Y Y' i := by
  classical
  have := Fintype.ofFinite V
  have hx_reg := hG.2.2 x
  have hz_reg := hG.2.2 z
  have hxz : G.dist x z = i := hG.2.1.mem_distSphere_iff.mp hz
  have hzx : G.dist z x = i := (dist_comm (u := z) (v := x)).trans hxz
  have hi_le_z : i ≤ eccentVal G z := hzx ▸ hz_reg.dist_le_eccentVal x
  have h2_le_x : 2 ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; omega
  have hc2_pos : 0 < cLeft G Y Y' 2 := hG.pos_cLeft (by decide) (by omega)
  let S : Finset V := (G.distSphere x 2 ∩ G.distSphere z i).toFinset
  let U₁ : Finset V := (G.distSphere x 1 ∩ G.distSphere z (i - 1)).toFinset
  let U₂ : Finset V := (G.distSphere x 1 ∩ G.distSphere z (i + 1)).toFinset
  have hS_card : S.card = (G.distSphere x 2 ∩ G.distSphere z i).ncard := by
    dsimp only [S]; rw [← Set.ncard_eq_toFinset_card']
  have hsum_S : ∀ w ∈ S, cLeft G Y Y' 2 =
      #(U₁.filter fun u ↦ G.Adj u w) + #(U₂.filter fun u ↦ G.Adj u w) := by
    intro w hw
    have hw' : G.dist x w = 2 ∧ G.dist z w = i := by
      simpa [S, hG.2.1.mem_distSphere_iff] using hw
    have hc2w : cLeft G Y Y' 2 = (G.neighborSet w ∩ G.distSphere x 1).ncard := by
      rw [hG.cLeft_eq hx, hx_reg.cParam_eq h2_le_x (hG.2.1.mem_distSphere_iff.mpr hw'.1),
        neighborSphereCount_def]
    let Nw : Finset V := (G.neighborSet w ∩ G.distSphere x 1).toFinset
    have hNw_card : (G.neighborSet w ∩ G.distSphere x 1).ncard = Nw.card := by
      dsimp only [Nw]; rw [Set.ncard_eq_toFinset_card']
    have hdisj : Disjoint (U₁.filter fun u ↦ G.Adj u w) (U₂.filter fun u ↦ G.Adj u w) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
        simp only [U₁, U₂, Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff,
          hG.2.1.mem_distSphere_iff] at hu1 hu2
        omega
    have hunion : Nw = (U₁.filter fun u ↦ G.Adj u w) ∪ (U₂.filter fun u ↦ G.Adj u w) := by
      ext u
      simp only [Nw, U₁, U₂, Finset.mem_union, Finset.mem_filter, Set.mem_toFinset,
        Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff]
      refine ⟨fun ⟨hwu, hxu⟩ ↦ ?_,
        by rintro (⟨⟨hxu, hzu⟩, huw⟩ | ⟨⟨hxu, hzu⟩, huw⟩) <;> exact ⟨huw.symm, hxu⟩⟩
      have hne := hG.1.dist_ne_of_adj hG.2.1 z hwu.symm
      rcases hwu.symm.diff_dist_adj (u := z) with h0 | h1' | h2'
      · rw [hw'.2] at h0; omega
      · rw [hw'.2] at h1'; exact Or.inl ⟨⟨hxu, by omega⟩, hwu.symm⟩
      · rw [hw'.2] at h2'; exact Or.inr ⟨⟨hxu, by omega⟩, hwu.symm⟩
    rw [hc2w, hNw_card, hunion, Finset.card_union_of_disjoint hdisj]
  have hU₁_card : U₁.card = cParam G z i := by
    have hset : G.distSphere x 1 ∩ G.distSphere z (i - 1) =
        G.neighborSet x ∩ G.distSphere z (i - 1) := by
      ext u
      simp only [Set.mem_inter_iff, distSphere_one, mem_neighborSet, hG.2.1.mem_distSphere_iff]
    dsimp only [U₁]
    rw [← Set.ncard_eq_toFinset_card', hset, ← neighborSphereCount_def,
      hz_reg.cParam_eq hi_le_z (hG.2.1.mem_distSphere_iff.mpr hzx)]
  have hU₂_card : U₂.card = bParam G z i := by
    have hset : G.distSphere x 1 ∩ G.distSphere z (i + 1) =
        G.neighborSet x ∩ G.distSphere z (i + 1) := by
      ext u
      simp only [Set.mem_inter_iff, distSphere_one, mem_neighborSet, hG.2.1.mem_distSphere_iff]
    dsimp only [U₂]
    rw [← Set.ncard_eq_toFinset_card', hset, ← neighborSphereCount_def,
      hz_reg.bParam_eq hi_le_z (hG.2.1.mem_distSphere_iff.mpr hzx)]
  have hsum_U₁ : ∀ u ∈ U₁, bParam G z (i - 1) - 1 = #(S.filter fun w ↦ G.Adj u w) := by
    intro u hu
    have hu' : G.dist x u = 1 ∧ G.dist z u = i - 1 := by
      simpa [U₁, hG.2.1.mem_distSphere_iff] using hu
    have hxu_adj : G.Adj x u := dist_eq_one_iff_adj.mp hu'.1
    have hle : i - 1 ≤ eccentVal G z := hu'.2 ▸ hz_reg.dist_le_eccentVal u
    have hb_eq : bParam G z (i - 1) = (G.neighborSet u ∩ G.distSphere z i).ncard := by
      rw [hz_reg.bParam_eq hle (hG.2.1.mem_distSphere_iff.mpr hu'.2), neighborSphereCount_def]
      have hsub : i - 1 + 1 = i := by omega
      rw [hsub]
    have hx_mem : x ∈ G.neighborSet u ∩ G.distSphere z i :=
      ⟨hxu_adj.symm, hG.2.1.mem_distSphere_iff.mpr hzx⟩
    have hset : ((G.neighborSet u ∩ G.distSphere z i) \ {x}) =
        (S.filter fun w ↦ G.Adj u w : Set V) := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff,
        Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, S, Set.mem_toFinset]
      refine ⟨fun ⟨⟨huw, hzw⟩, hwx⟩ ↦ ⟨⟨?_, hzw⟩, huw⟩,
        fun ⟨⟨hxw2, hzw⟩, huw⟩ ↦ ⟨⟨huw, hzw⟩, fun h ↦ by subst h; simp at hxw2⟩⟩
      have htri : G.dist x w ≤ G.dist x u + G.dist u w := hG.2.1.dist_triangle
      have huw_d : G.dist u w = 1 := dist_eq_one_iff_adj.mpr huw
      have hne1 : G.dist x w ≠ 1 := fun h1 ↦ by
        have := hG.1.dist_ne_of_adj hG.2.1 x huw; omega
      have hne0 : G.dist x w ≠ 0 := fun h0 ↦ hwx (hG.2.1.dist_eq_zero_iff.mp h0).symm
      omega
    rw [hb_eq, ← Set.ncard_singleton x, ← Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem),
      hset, Set.ncard_coe_finset]
  have hsum_U₂ : ∀ u ∈ U₂, cParam G z (i + 1) - 1 = #(S.filter fun w ↦ G.Adj u w) := by
    intro u hu
    have hu' : G.dist x u = 1 ∧ G.dist z u = i + 1 := by
      simpa [U₂, hG.2.1.mem_distSphere_iff] using hu
    have hxu_adj : G.Adj x u := dist_eq_one_iff_adj.mp hu'.1
    have hle : i + 1 ≤ eccentVal G z := hu'.2 ▸ hz_reg.dist_le_eccentVal u
    have hc_eq : cParam G z (i + 1) = (G.neighborSet u ∩ G.distSphere z i).ncard := by
      rw [hz_reg.cParam_eq hle (hG.2.1.mem_distSphere_iff.mpr hu'.2), neighborSphereCount_def]
      have hsub : i + 1 - 1 = i := by omega
      rw [hsub]
    have hx_mem : x ∈ G.neighborSet u ∩ G.distSphere z i :=
      ⟨hxu_adj.symm, hG.2.1.mem_distSphere_iff.mpr hzx⟩
    have hset : ((G.neighborSet u ∩ G.distSphere z i) \ {x}) =
        (S.filter fun w ↦ G.Adj u w : Set V) := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff,
        Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, S, Set.mem_toFinset]
      refine ⟨fun ⟨⟨huw, hzw⟩, hwx⟩ ↦ ⟨⟨?_, hzw⟩, huw⟩,
        fun ⟨⟨hxw2, hzw⟩, huw⟩ ↦ ⟨⟨huw, hzw⟩, fun h ↦ by subst h; simp at hxw2⟩⟩
      have htri : G.dist x w ≤ G.dist x u + G.dist u w := hG.2.1.dist_triangle
      have huw_d : G.dist u w = 1 := dist_eq_one_iff_adj.mpr huw
      have hne1 : G.dist x w ≠ 1 := fun h1 ↦ by
        have := hG.1.dist_ne_of_adj hG.2.1 x huw; omega
      have hne0 : G.dist x w ≠ 0 := fun h0 ↦ hwx (hG.2.1.dist_eq_zero_iff.mp h0).symm
      omega
    rw [hc_eq, ← Set.ncard_singleton x, ← Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem),
      hset, Set.ncard_coe_finset]
  have hprod : S.card * cLeft G Y Y' 2 =
      bParam G z i * (cParam G z (i + 1) - 1) + cParam G z i * (bParam G z (i - 1) - 1) := by
    have hsw1 : (∑ w ∈ S, ∑ u ∈ U₁, if G.Adj u w then 1 else 0) =
        ∑ u ∈ U₁, ∑ w ∈ S, if G.Adj u w then 1 else 0 := Finset.sum_comm
    have hsw2 : (∑ w ∈ S, ∑ u ∈ U₂, if G.Adj u w then 1 else 0) =
        ∑ u ∈ U₂, ∑ w ∈ S, if G.Adj u w then 1 else 0 := Finset.sum_comm
    calc
      S.card * cLeft G Y Y' 2 = ∑ w ∈ S, cLeft G Y Y' 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ w ∈ S, (#(U₁.filter fun u ↦ G.Adj u w) + #(U₂.filter fun u ↦ G.Adj u w)) :=
        Finset.sum_congr rfl hsum_S
      _ = (∑ w ∈ S, #(U₁.filter fun u ↦ G.Adj u w)) +
            (∑ w ∈ S, #(U₂.filter fun u ↦ G.Adj u w)) := Finset.sum_add_distrib
      _ = (∑ u ∈ U₁, #(S.filter fun w ↦ G.Adj u w)) +
            (∑ u ∈ U₂, #(S.filter fun w ↦ G.Adj u w)) := by
        simp_rw [Finset.card_filter]; rw [hsw1, hsw2]
      _ = (∑ u ∈ U₁, (bParam G z (i - 1) - 1)) + (∑ u ∈ U₂, (cParam G z (i + 1) - 1)) := by
        rw [Finset.sum_congr rfl hsum_U₁, Finset.sum_congr rfl hsum_U₂]
      _ = cParam G z i * (bParam G z (i - 1) - 1) + bParam G z i * (cParam G z (i + 1) - 1) := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hU₁_card, hU₂_card]
      _ = bParam G z i * (cParam G z (i + 1) - 1) + cParam G z i * (bParam G z (i - 1) - 1) :=
        Nat.add_comm _ _
  rw [← hS_card, ← Nat.mul_div_cancel S.card hc2_pos, hprod, pTwoI]
  split_ifs with hev
  · have hzY : z ∈ Y := by
      have hev' := (hG.1.even_dist_iff hG.2.1 x z).mp (hxz.symm ▸ hev)
      exact hev'.mp hx
    rw [hG.bLeft_eq hzY i, hG.cLeft_eq hzY (i + 1), hG.cLeft_eq hzY i, hG.bLeft_eq hzY (i - 1)]
  · have hz_not_Y : z ∉ Y := by
      intro hzY
      have hev' : Even (G.dist x z) := (hG.1.even_dist_iff hG.2.1 x z).mpr ⟨fun _ ↦ hzY, fun _ ↦ hx⟩
      exact hev (hxz ▸ hev')
    have hzY' : z ∈ Y' := (hG.1.mem_or_mem z).resolve_left hz_not_Y
    rw [hG.bRight_eq hzY' i, hG.cRight_eq hzY' (i + 1),
      hG.cRight_eq hzY' i, hG.bRight_eq hzY' (i - 1)]

/-- Exact product formula `c_2 * p^i_{2,i} = b_i(c_{i+1}-1) + c_i(b_{i-1}-1)`
(or primed when `i` is odd). -/
lemma IsBipartiteDistanceRegularized.cLeft_two_mul_pTwoI
    (hG : IsBipartiteDistanceRegularized G Y Y')
    (hD : 3 ≤ eccentLeft G Y Y') {i : ℕ} (hi1 : 2 ≤ i) (_hi2 : i ≤ eccentLeft G Y Y' - 1) :
    cLeft G Y Y' 2 * pTwoI G Y Y' i =
      if Even i then
        bLeft G Y Y' i * (cLeft G Y Y' (i + 1) - 1) +
          cLeft G Y Y' i * (bLeft G Y Y' (i - 1) - 1)
      else
        bRight G Y Y' i * (cRight G Y Y' (i + 1) - 1) +
          cRight G Y Y' i * (bRight G Y Y' (i - 1) - 1) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x, hx⟩ := hG.1.2.2.1
  have hix : i ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; omega
  obtain ⟨z, hz⟩ := (hG.2.2 x).exists_dist_eq hix
  have hxz : G.dist x z = i := hG.2.1.mem_distSphere_iff.mp hz
  have hzx : G.dist z x = i := (dist_comm (u := z) (v := x)).trans hxz
  have hi_le_z : i ≤ eccentVal G z := hzx ▸ (hG.2.2 z).dist_le_eccentVal x
  have h2_le_x : 2 ≤ eccentVal G x := by rw [← hG.eccentLeft_eq hx]; omega
  let S : Finset V := (G.distSphere x 2 ∩ G.distSphere z i).toFinset
  let U₁ : Finset V := (G.distSphere x 1 ∩ G.distSphere z (i - 1)).toFinset
  let U₂ : Finset V := (G.distSphere x 1 ∩ G.distSphere z (i + 1)).toFinset
  have hS_card : S.card = pTwoI G Y Y' i := by
    dsimp only [S]
    rw [← Set.ncard_eq_toFinset_card',
      hG.ncard_distSphere_two_inter_eq_pTwoI hD hi1 _hi2 hx hz]
  have hU₁_card : U₁.card = cParam G z i := by
    have hset : G.distSphere x 1 ∩ G.distSphere z (i - 1) =
        G.neighborSet x ∩ G.distSphere z (i - 1) := by
      ext u
      simp only [Set.mem_inter_iff, distSphere_one, mem_neighborSet, hG.2.1.mem_distSphere_iff]
    dsimp only [U₁]
    rw [← Set.ncard_eq_toFinset_card', hset, ← neighborSphereCount_def,
      (hG.2.2 z).cParam_eq hi_le_z (hG.2.1.mem_distSphere_iff.mpr hzx)]
  have hU₂_card : U₂.card = bParam G z i := by
    have hset : G.distSphere x 1 ∩ G.distSphere z (i + 1) =
        G.neighborSet x ∩ G.distSphere z (i + 1) := by
      ext u
      simp only [Set.mem_inter_iff, distSphere_one, mem_neighborSet, hG.2.1.mem_distSphere_iff]
    dsimp only [U₂]
    rw [← Set.ncard_eq_toFinset_card', hset, ← neighborSphereCount_def,
      (hG.2.2 z).bParam_eq hi_le_z (hG.2.1.mem_distSphere_iff.mpr hzx)]
  have hsum_S : ∀ w ∈ S, cLeft G Y Y' 2 =
      #(U₁.filter fun u ↦ G.Adj u w) + #(U₂.filter fun u ↦ G.Adj u w) := by
    intro w hw
    have hw' : G.dist x w = 2 ∧ G.dist z w = i := by
      simpa [S, hG.2.1.mem_distSphere_iff] using hw
    have hc2w : cLeft G Y Y' 2 = (G.neighborSet w ∩ G.distSphere x 1).ncard := by
      rw [hG.cLeft_eq hx, (hG.2.2 x).cParam_eq h2_le_x (hG.2.1.mem_distSphere_iff.mpr hw'.1),
        neighborSphereCount_def]
    let Nw : Finset V := (G.neighborSet w ∩ G.distSphere x 1).toFinset
    have hdisj : Disjoint (U₁.filter fun u ↦ G.Adj u w) (U₂.filter fun u ↦ G.Adj u w) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
        simp only [U₁, U₂, Finset.mem_filter, Set.mem_toFinset, Set.mem_inter_iff,
          hG.2.1.mem_distSphere_iff] at hu1 hu2; omega
    have hunion : Nw = (U₁.filter fun u ↦ G.Adj u w) ∪ (U₂.filter fun u ↦ G.Adj u w) := by
      ext u
      simp only [Nw, U₁, U₂, Finset.mem_union, Finset.mem_filter, Set.mem_toFinset,
        Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff]
      refine ⟨fun ⟨hwu, hxu⟩ ↦ ?_,
        by rintro (⟨⟨hxu, hzu⟩, huw⟩ | ⟨⟨hxu, hzu⟩, huw⟩) <;> exact ⟨huw.symm, hxu⟩⟩
      have hne := hG.1.dist_ne_of_adj hG.2.1 z hwu.symm
      rcases hwu.symm.diff_dist_adj (u := z) with h0 | h1' | h2'
      · rw [hw'.2] at h0; omega
      · rw [hw'.2] at h1'; exact Or.inl ⟨⟨hxu, by omega⟩, hwu.symm⟩
      · rw [hw'.2] at h2'; exact Or.inr ⟨⟨hxu, by omega⟩, hwu.symm⟩
    have hNw_card : (G.neighborSet w ∩ G.distSphere x 1).ncard = Nw.card := by
      dsimp only [Nw]; rw [Set.ncard_eq_toFinset_card']
    rw [hc2w, hNw_card, hunion, Finset.card_union_of_disjoint hdisj]
  have hsum_U₁ : ∀ u ∈ U₁, bParam G z (i - 1) - 1 = #(S.filter fun w ↦ G.Adj u w) := by
    intro u hu
    have hu' : G.dist x u = 1 ∧ G.dist z u = i - 1 := by
      simpa [U₁, hG.2.1.mem_distSphere_iff] using hu
    have hxu_adj : G.Adj x u := dist_eq_one_iff_adj.mp hu'.1
    have hb_eq : bParam G z (i - 1) = (G.neighborSet u ∩ G.distSphere z i).ncard := by
      rw [(hG.2.2 z).bParam_eq (hu'.2 ▸ (hG.2.2 z).dist_le_eccentVal u)
        (hG.2.1.mem_distSphere_iff.mpr hu'.2), neighborSphereCount_def]
      have hsub : i - 1 + 1 = i := by omega
      rw [hsub]
    have hx_mem : x ∈ G.neighborSet u ∩ G.distSphere z i :=
      ⟨hxu_adj.symm, hG.2.1.mem_distSphere_iff.mpr hzx⟩
    have hset : ((G.neighborSet u ∩ G.distSphere z i) \ {x}) =
        (S.filter fun w ↦ G.Adj u w : Set V) := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff,
        Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, S, Set.mem_toFinset]
      refine ⟨fun ⟨⟨huw, hzw⟩, hwx⟩ ↦ ⟨⟨?_, hzw⟩, huw⟩,
        fun ⟨⟨hxw2, hzw⟩, huw⟩ ↦ ⟨⟨huw, hzw⟩, fun h ↦ by subst h; simp at hxw2⟩⟩
      have htri : G.dist x w ≤ G.dist x u + G.dist u w := hG.2.1.dist_triangle
      have huw_d : G.dist u w = 1 := dist_eq_one_iff_adj.mpr huw
      have hne1 : G.dist x w ≠ 1 := fun h1 ↦ by
        have := hG.1.dist_ne_of_adj hG.2.1 x huw; omega
      have hne0 : G.dist x w ≠ 0 := fun h0 ↦ hwx (hG.2.1.dist_eq_zero_iff.mp h0).symm
      omega
    have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem)
    rw [Set.ncard_singleton] at hsdiff
    rw [hb_eq, ← hsdiff, hset, Set.ncard_coe_finset]
  have hsum_U₂ : ∀ u ∈ U₂, cParam G z (i + 1) - 1 = #(S.filter fun w ↦ G.Adj u w) := by
    intro u hu
    have hu' : G.dist x u = 1 ∧ G.dist z u = i + 1 := by
      simpa [U₂, hG.2.1.mem_distSphere_iff] using hu
    have hxu_adj : G.Adj x u := dist_eq_one_iff_adj.mp hu'.1
    have hc_eq : cParam G z (i + 1) = (G.neighborSet u ∩ G.distSphere z i).ncard := by
      rw [(hG.2.2 z).cParam_eq (hu'.2 ▸ (hG.2.2 z).dist_le_eccentVal u)
        (hG.2.1.mem_distSphere_iff.mpr hu'.2), neighborSphereCount_def]
      have hsub : i + 1 - 1 = i := by omega
      rw [hsub]
    have hx_mem : x ∈ G.neighborSet u ∩ G.distSphere z i :=
      ⟨hxu_adj.symm, hG.2.1.mem_distSphere_iff.mpr hzx⟩
    have hset : ((G.neighborSet u ∩ G.distSphere z i) \ {x}) =
        (S.filter fun w ↦ G.Adj u w : Set V) := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_inter_iff, mem_neighborSet, hG.2.1.mem_distSphere_iff,
        Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, S, Set.mem_toFinset]
      refine ⟨fun ⟨⟨huw, hzw⟩, hwx⟩ ↦ ⟨⟨?_, hzw⟩, huw⟩,
        fun ⟨⟨hxw2, hzw⟩, huw⟩ ↦ ⟨⟨huw, hzw⟩, fun h ↦ by subst h; simp at hxw2⟩⟩
      have htri : G.dist x w ≤ G.dist x u + G.dist u w := hG.2.1.dist_triangle
      have huw_d : G.dist u w = 1 := dist_eq_one_iff_adj.mpr huw
      have hne1 : G.dist x w ≠ 1 := fun h1 ↦ by
        have := hG.1.dist_ne_of_adj hG.2.1 x huw; omega
      have hne0 : G.dist x w ≠ 0 := fun h0 ↦ hwx (hG.2.1.dist_eq_zero_iff.mp h0).symm
      omega
    have hsdiff := Set.ncard_sdiff (Set.singleton_subset_iff.mpr hx_mem)
    rw [Set.ncard_singleton] at hsdiff
    rw [hc_eq, ← hsdiff, hset, Set.ncard_coe_finset]
  have hprod : cLeft G Y Y' 2 * pTwoI G Y Y' i =
      bParam G z i * (cParam G z (i + 1) - 1) + cParam G z i * (bParam G z (i - 1) - 1) := by
    have hsw1 : (∑ w ∈ S, ∑ u ∈ U₁, if G.Adj u w then 1 else 0) =
        ∑ u ∈ U₁, ∑ w ∈ S, if G.Adj u w then 1 else 0 := Finset.sum_comm
    have hsw2 : (∑ w ∈ S, ∑ u ∈ U₂, if G.Adj u w then 1 else 0) =
        ∑ u ∈ U₂, ∑ w ∈ S, if G.Adj u w then 1 else 0 := Finset.sum_comm
    calc
      cLeft G Y Y' 2 * pTwoI G Y Y' i = S.card * cLeft G Y Y' 2 := by rw [hS_card, Nat.mul_comm]
      _ = ∑ w ∈ S, cLeft G Y Y' 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ w ∈ S, (#(U₁.filter fun u ↦ G.Adj u w) + #(U₂.filter fun u ↦ G.Adj u w)) :=
        Finset.sum_congr rfl hsum_S
      _ = (∑ w ∈ S, #(U₁.filter fun u ↦ G.Adj u w)) +
            (∑ w ∈ S, #(U₂.filter fun u ↦ G.Adj u w)) := Finset.sum_add_distrib
      _ = (∑ u ∈ U₁, #(S.filter fun w ↦ G.Adj u w)) +
            (∑ u ∈ U₂, #(S.filter fun w ↦ G.Adj u w)) := by
        simp_rw [Finset.card_filter]; rw [hsw1, hsw2]
      _ = (∑ u ∈ U₁, (bParam G z (i - 1) - 1)) + (∑ u ∈ U₂, (cParam G z (i + 1) - 1)) := by
        rw [Finset.sum_congr rfl hsum_U₁, Finset.sum_congr rfl hsum_U₂]
      _ = cParam G z i * (bParam G z (i - 1) - 1) + bParam G z i * (cParam G z (i + 1) - 1) := by
        rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hU₁_card, hU₂_card]
      _ = bParam G z i * (cParam G z (i + 1) - 1) + cParam G z i * (bParam G z (i - 1) - 1) :=
        Nat.add_comm _ _
  rw [hprod]
  split_ifs with hev
  · have hzY : z ∈ Y := ((hG.1.even_dist_iff hG.2.1 x z).mp (hxz.symm ▸ hev)).mp hx
    rw [hG.bLeft_eq hzY i, hG.cLeft_eq hzY (i + 1), hG.cLeft_eq hzY i, hG.bLeft_eq hzY (i - 1)]
  · have hzY' : z ∈ Y' := (hG.1.mem_or_mem z).resolve_left fun hzY ↦
      hev (hxz ▸ (hG.1.even_dist_iff hG.2.1 x z).mpr ⟨fun _ ↦ hzY, fun _ ↦ hx⟩)
    rw [hG.bRight_eq hzY' i, hG.cRight_eq hzY' (i + 1),
      hG.cRight_eq hzY' i, hG.bRight_eq hzY' (i - 1)]

end FiniteBipartite

end ColorClassParameters

end Papers.arxiv_2308_09011
