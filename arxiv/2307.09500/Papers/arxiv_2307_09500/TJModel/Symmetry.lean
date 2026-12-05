module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09500.SingleSubgraph.GroundState
public import Papers.arxiv_2307_09500.SubgraphTree.Covering
public import Papers.arxiv_2307_09500.TJModel.BlockFlavor

/-!
# Block Flavor Symmetry and Single-Hole Basis Actions for the `SU(N)` `t`-`J` Model

This module establishes the block-local and global `SU(N)`/`S_N` symmetries and single-hole
configuration-space actions of the `SU(N)` `t`-`J` Hamiltonian `tjOp` (Section IV,
, Eqs. (16)–(18) of Kim and Katsura, `arXiv:2307.09500v1`):

1. **Block-level `𝔰𝔩_N` commutation**: proves that `blockFlavorOp B a₀ b₀` commutes with
   `gutzwillerProj`, with `singletHoppingOp K i j k` when `{i, j, k} ⊆ B` or `{i, j, k} ∩ B = ∅`,
   and on `SingleHoleSubspace` with `heisenbergBondOp J i j` (`a₀ ≠ b₀`) when
   `(i ∈ B ∧ j ∈ B) ∨ (i ∉ B ∧ j ∉ B)`.
2. **Global `SU(N)` and `S_N` invariance**: specializes `B = Finset.univ` to deduce
   `flavorRaiseLower_comm_tjOp_singleHole` and proves `flavorPermOp_tjOp_singleHole` on
   `SingleHoleSubspace`.
3. **Single-hole basis actions**: proves `heisenbergBondOp_fockBasis_singleHole`,
   `singletHoppingOp_fockBasis_eq_zero_of_occ`, and `singletHoppingOp_fockBasis_singleHole_span`.

## Main declarations

* `blockFlavorOp_comp_gutzwillerProj`, `blockFlavorOp_comm_singletHoppingOp`,
  `SingleHoleState.swapSites`, `heisenbergBondOp_fockBasis_singleHole`,
  `blockFlavorOp_comm_heisenbergBondOp_singleHole`: single-hole swaps and block `SU(N)` symmetry.
* `flavorRaiseLower_comm_tjOp_singleHole`, `flavorPermOp_tjOp_singleHole`: global `SU(N)` and
  `S_N` symmetries of `tjOp G params` on `SingleHoleSubspace`.
* `singletHoppingOp_fockBasis_eq_zero_of_occ`, `singletHoppingOp_fockBasis_singleHole_span`:
  vanishing and single-hole transition properties of `singletHoppingOp`.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Eqs. (16)–(18) and proofs of Corollaries 1–2, lines 362–412).

## Formalization Notes

* Line 357 of `main.tex` omits the leading minus sign in the inline
  definition of `\hat K_{ijk}` relative to Eq. (16) line 347 and Eq. (18) line 390 (`-K_{ijk}/2`).
  We follow Eq. (16) line 347 and Eq. (18) (`singletHoppingOp` with `-K`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09500

/-! ### 1. Reusable single-hole configuration swaps & block-level `SU(N)` commutation -/

section BlockSymmetry

variable {V : Type*} {N : ℕ}

private lemma ofLex_mode_fst (v : V) (a : Fin N) : (ofLex (modeIdx v a)).1 = v := rfl
private lemma ofLex_mode_snd (v : V) (a : Fin N) : (ofLex (modeIdx v a)).2 = a := rfl

private lemma isSingleOccupancy_insert_erase_site [DecidableEq V] (v : V) (a b : Fin N)
    {S : Finset (V ×ₗ Fin N)} (hb : modeIdx v b ∈ S) (ha : modeIdx v a ∉ S.erase (modeIdx v b)) :
    IsSingleOccupancy (insert (modeIdx v a) (S.erase (modeIdx v b))) ↔ IsSingleOccupancy S := by
  classical
  have hcard : ∀ u : V,
      ((insert (modeIdx v a) (S.erase (modeIdx v b))).filter (fun p ↦ (ofLex p).1 = u)).card =
        (S.filter (fun p ↦ (ofLex p).1 = u)).card := fun u ↦ by
    have ha_er : modeIdx v a ∉ (S.erase (modeIdx v b)).filter (fun p ↦ (ofLex p).1 = u) :=
      fun h ↦ ha (Finset.mem_filter.mp h).1
    by_cases huv : v = u
    · subst huv
      rw [Finset.filter_insert, ofLex_mode_fst, ite_eq_left rfl, Finset.card_insert_of_notMem ha_er,
        Finset.filter_erase,
        Finset.card_erase_add_one (s := S.filter (fun p ↦ (ofLex p).1 = v))
          (Finset.mem_filter.mpr ⟨hb, rfl⟩)]
    · rw [Finset.filter_insert, ofLex_mode_fst, ite_eq_right huv, Finset.filter_erase,
        Finset.erase_eq_of_notMem (s := S.filter (fun p ↦ (ofLex p).1 = u))
          fun h ↦ huv (Finset.mem_filter.mp h).2]
  simp only [isSingleOccupancy_iff, hcard]

/-- `blockFlavorOp B a b` commutes with `gutzwillerProj` on `FockSpace V N`. -/
theorem blockFlavorOp_comp_gutzwillerProj [Fintype V] [LinearOrder V] (B : Finset V)
    (a b : Fin N) :
    blockFlavorOp (V := V) B a b ∘ₗ gutzwillerProj =
      gutzwillerProj ∘ₗ blockFlavorOp (V := V) B a b := by
  classical
  refine fockBasis.ext fun S ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, blockFlavorOp_def, gutzwillerProj_fockBasis]
  by_cases hocc : IsSingleOccupancy S
  · rw [ite_eq_left hocc, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [LinearMap.comp_apply, annihilateOp_fockBasis]
    by_cases hvb : modeIdx v b ∈ S
    · rw [ite_eq_left hvb, map_smul, map_smul, createOp_fockBasis]
      by_cases hva : modeIdx v a ∈ S.erase (modeIdx v b)
      · rw [ite_eq_left hva, map_zero, smul_zero]
      · rw [ite_eq_right hva, map_smul, gutzwillerProj_fockBasis,
          ite_eq_left ((isSingleOccupancy_insert_erase_site v a b hvb hva).mpr hocc)]
    · rw [ite_eq_right hvb, map_zero, map_zero]
  · rw [ite_eq_right hocc, map_zero, LinearMap.sum_apply, map_sum]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [LinearMap.comp_apply, annihilateOp_fockBasis]
    by_cases hvb : modeIdx v b ∈ S
    · rw [ite_eq_left hvb, map_smul, map_smul, createOp_fockBasis]
      by_cases hva : modeIdx v a ∈ S.erase (modeIdx v b)
      · rw [ite_eq_left hva, map_zero, smul_zero]
      · rw [ite_eq_right hva, map_smul, gutzwillerProj_fockBasis,
          ite_eq_right fun h ↦ hocc ((isSingleOccupancy_insert_erase_site v a b hvb hva).mp h),
          smul_zero, smul_zero]
    · rw [ite_eq_right hvb, map_zero, map_zero]

private lemma sum_strict_lt_double_bondSinglet [DecidableEq V] (i j k : V) :
    (2 : ℝ) • ∑ c : Fin N, ∑ d ∈ Finset.univ.filter (fun d : Fin N ↦ c < d),
        bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d =
      ∑ c : Fin N, ∑ d : Fin N,
        bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d := by
  have hdiag : ∀ c : Fin N,
      bondSingletCreate (V := V) j k c c ∘ₗ bondSingletAnnihilate i j c c = 0 := fun c ↦ by
    refine LinearMap.ext fun ψ ↦ ?_
    simp only [LinearMap.comp_apply, bondSingletAnnihilate_def, sub_self, smul_zero, map_zero,
      LinearMap.zero_apply]
  have hswap : ∀ c d : Fin N,
      bondSingletCreate (V := V) j k d c ∘ₗ bondSingletAnnihilate i j d c =
      bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d := fun c d ↦ by
    rw [bondSingletCreate_swap_flavors, bondSingletAnnihilate_swap_flavors,
      LinearMap.neg_comp, LinearMap.comp_neg, neg_neg]
  have hsplit : (∑ c : Fin N, ∑ d : Fin N,
        bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d) =
      (∑ c : Fin N, ∑ d ∈ Finset.univ.filter (fun d : Fin N ↦ c < d),
        bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d) +
      (∑ c : Fin N, ∑ d ∈ Finset.univ.filter (fun d : Fin N ↦ d < c),
        bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hsplit_d : ∀ d : Fin N,
        (bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d) =
        (if c < d then bondSingletCreate j k c d ∘ₗ bondSingletAnnihilate i j c d else 0) +
        (if d < c then bondSingletCreate j k c d ∘ₗ bondSingletAnnihilate i j c d else 0) :=
      fun d ↦ by
        rcases lt_trichotomy c d with hlt | rfl | hgt
        · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), add_zero]
        · rw [ite_eq_right (lt_irrefl c), add_zero, hdiag]
        · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, zero_add]
    conv_lhs => arg 2; ext d; rw [hsplit_d d]
    rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  have hgt_eq :
      (∑ c : Fin N, ∑ d ∈ Finset.univ.filter (fun d : Fin N ↦ d < c),
        bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d) =
      ∑ c : Fin N, ∑ d ∈ Finset.univ.filter (fun d : Fin N ↦ c < d),
        bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> [exact (hswap c d).symm; rfl]
  rw [hsplit, hgt_eq, two_smul]

private lemma createOp_annihilateOp_comm_createOp_ne [DecidableEq V] {v x : V} (hvx : v ≠ x)
    (a b c : Fin N) (ψ : FockSpace V N) :
    createOp v a (annihilateOp v b (createOp x c ψ)) =
      createOp x c (createOp v a (annihilateOp v b ψ)) := by
  have h1 := LinearMap.congr_fun (createOp_comp_createOp_anticomm v x a c) (annihilateOp v b ψ)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1
  rw [annihilateOp_createOp_of_ne (by simp [hvx]), map_neg, eq_neg_of_add_eq_zero_left h1,
    neg_neg]

private lemma createOp_annihilateOp_comm_annihilateOp_ne [DecidableEq V] {v x : V} (hvx : v ≠ x)
    (a b c : Fin N) (ψ : FockSpace V N) :
    createOp v a (annihilateOp v b (annihilateOp x c ψ)) =
      annihilateOp x c (createOp v a (annihilateOp v b ψ)) := by
  have h1 := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm v x b c) ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1
  rw [eq_neg_of_add_eq_zero_left h1, map_neg, annihilateOp_createOp_of_ne (by simp [hvx.symm])]

private lemma createOp_annihilateOp_commutator_createOp_self [DecidableEq V] (x : V)
    (a b c : Fin N) (ψ : FockSpace V N) :
    createOp x a (annihilateOp x b (createOp x c ψ)) -
      createOp x c (createOp x a (annihilateOp x b ψ)) =
      if b = c then createOp x a ψ else 0 := by
  have h1 := LinearMap.congr_fun (createOp_comp_createOp_anticomm x x a c) (annihilateOp x b ψ)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1
  by_cases hbc : b = c
  · subst hbc
    rw [ite_eq_left rfl, annihilateOp_createOp_self, map_sub, eq_neg_of_add_eq_zero_left h1]
    abel
  · rw [ite_eq_right hbc, annihilateOp_createOp_of_ne (by simp [hbc]), map_neg,
      eq_neg_of_add_eq_zero_left h1, neg_neg, sub_self]

private lemma createOp_annihilateOp_commutator_annihilateOp_self [DecidableEq V] (x : V)
    (a b c : Fin N) (ψ : FockSpace V N) :
    createOp x a (annihilateOp x b (annihilateOp x c ψ)) -
      annihilateOp x c (createOp x a (annihilateOp x b ψ)) =
      if a = c then - annihilateOp x b ψ else 0 := by
  have h1 := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm x x b c) ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1
  rw [eq_neg_of_add_eq_zero_left h1, map_neg]
  by_cases hac : a = c
  · subst hac; rw [ite_eq_left rfl, annihilateOp_createOp_self]; abel
  · rw [ite_eq_right hac, annihilateOp_createOp_of_ne (by simp [Ne.symm hac])]; abel

private lemma blockFlavorOp_commutator_createOp [DecidableEq V] {B : Finset V} {x : V}
    (hx : x ∈ B) (a b c : Fin N) (ψ : FockSpace V N) :
    blockFlavorOp B a b (createOp x c ψ) - createOp x c (blockFlavorOp B a b ψ) =
      if b = c then createOp x a ψ else 0 := by
  rw [blockFlavorOp_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    ← Finset.sum_sub_distrib, ← Finset.add_sum_erase B _ hx]
  have hzero : ∑ v ∈ B.erase x,
      ((createOp v a ∘ₗ annihilateOp v b) (createOp x c ψ) -
        createOp x c ((createOp v a ∘ₗ annihilateOp v b) ψ)) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      simp only [LinearMap.comp_apply]
      rw [createOp_annihilateOp_comm_createOp_ne (Finset.mem_erase.mp hv).1, sub_self]
  rw [hzero, add_zero]
  exact createOp_annihilateOp_commutator_createOp_self x a b c ψ

private lemma blockFlavorOp_commutator_annihilateOp [DecidableEq V] {B : Finset V} {x : V}
    (hx : x ∈ B) (a b c : Fin N) (ψ : FockSpace V N) :
    blockFlavorOp B a b (annihilateOp x c ψ) - annihilateOp x c (blockFlavorOp B a b ψ) =
      if a = c then - annihilateOp x b ψ else 0 := by
  rw [blockFlavorOp_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    ← Finset.sum_sub_distrib, ← Finset.add_sum_erase B _ hx]
  have hzero : ∑ v ∈ B.erase x,
      ((createOp v a ∘ₗ annihilateOp v b) (annihilateOp x c ψ) -
        annihilateOp x c ((createOp v a ∘ₗ annihilateOp v b) ψ)) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      simp only [LinearMap.comp_apply]
      rw [createOp_annihilateOp_comm_annihilateOp_ne (Finset.mem_erase.mp hv).1, sub_self]
  rw [hzero, add_zero]
  exact createOp_annihilateOp_commutator_annihilateOp_self x a b c ψ

private lemma blockFlavorOp_comm_double_bondSinglet_mem [DecidableEq V] {B : Finset V}
    {i j k : V} (hi : i ∈ B) (hj : j ∈ B) (hk : k ∈ B) (a₀ b₀ : Fin N) (ψ : FockSpace V N) :
    blockFlavorOp B a₀ b₀
      (∑ c : Fin N, ∑ d : Fin N,
        bondSingletCreate j k c d (bondSingletAnnihilate i j c d ψ)) =
    ∑ c : Fin N, ∑ d : Fin N,
      bondSingletCreate j k c d (bondSingletAnnihilate i j c d (blockFlavorOp B a₀ b₀ ψ)) := by
  have hc_cre (c d : Fin N) (φ : FockSpace V N) :
      blockFlavorOp B a₀ b₀ (bondSingletCreate j k c d φ) -
        bondSingletCreate j k c d (blockFlavorOp B a₀ b₀ φ) =
      (if b₀ = c then bondSingletCreate j k a₀ d φ else 0) +
        (if b₀ = d then bondSingletCreate j k c a₀ φ else 0) := by
    have hcomp (x y : V) (hx : x ∈ B) (hy : y ∈ B) (p q : Fin N) (u : FockSpace V N) :
        blockFlavorOp B a₀ b₀ (createOp x p (createOp y q u)) -
          createOp x p (createOp y q (blockFlavorOp B a₀ b₀ u)) =
        (if b₀ = p then createOp x a₀ (createOp y q u) else 0) +
          (if b₀ = q then createOp x p (createOp y a₀ u) else 0) := by
      have h1 := blockFlavorOp_commutator_createOp hx a₀ b₀ p (createOp y q u)
      have h2 := congr_arg (createOp x p) (blockFlavorOp_commutator_createOp hy a₀ b₀ q u)
      rw [map_sub] at h2
      have hadd := congr_arg₂ (· + ·) h1 h2
      have heq : (blockFlavorOp B a₀ b₀ (createOp x p (createOp y q u)) -
          createOp x p (blockFlavorOp B a₀ b₀ (createOp y q u))) +
          (createOp x p (blockFlavorOp B a₀ b₀ (createOp y q u)) -
          createOp x p (createOp y q (blockFlavorOp B a₀ b₀ u))) =
          blockFlavorOp B a₀ b₀ (createOp x p (createOp y q u)) -
          createOp x p (createOp y q (blockFlavorOp B a₀ b₀ u)) := by abel
      rw [heq] at hadd; rw [hadd]; split_ifs <;> simp
    simp only [bondSingletCreate_def, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_smul, map_sub]
    rw [← smul_sub, sub_sub_sub_comm, hcomp k j hk hj d c φ, hcomp k j hk hj c d φ]
    split_ifs <;> module
  have hc_ann (c d : Fin N) (φ : FockSpace V N) :
      blockFlavorOp B a₀ b₀ (bondSingletAnnihilate i j c d φ) -
        bondSingletAnnihilate i j c d (blockFlavorOp B a₀ b₀ φ) =
      -(if a₀ = c then bondSingletAnnihilate i j b₀ d φ else 0) -
        (if a₀ = d then bondSingletAnnihilate i j c b₀ φ else 0) := by
    have hcomp (x y : V) (hx : x ∈ B) (hy : y ∈ B) (p q : Fin N) (u : FockSpace V N) :
        blockFlavorOp B a₀ b₀ (annihilateOp x p (annihilateOp y q u)) -
          annihilateOp x p (annihilateOp y q (blockFlavorOp B a₀ b₀ u)) =
        -(if a₀ = p then annihilateOp x b₀ (annihilateOp y q u) else 0) -
          (if a₀ = q then annihilateOp x p (annihilateOp y b₀ u) else 0) := by
      have h1 := blockFlavorOp_commutator_annihilateOp hx a₀ b₀ p (annihilateOp y q u)
      have h2 := congr_arg (annihilateOp x p) (blockFlavorOp_commutator_annihilateOp hy a₀ b₀ q u)
      rw [map_sub] at h2
      have hadd := congr_arg₂ (· + ·) h1 h2
      have heq : (blockFlavorOp B a₀ b₀ (annihilateOp x p (annihilateOp y q u)) -
          annihilateOp x p (blockFlavorOp B a₀ b₀ (annihilateOp y q u))) +
          (annihilateOp x p (blockFlavorOp B a₀ b₀ (annihilateOp y q u)) -
          annihilateOp x p (annihilateOp y q (blockFlavorOp B a₀ b₀ u))) =
          blockFlavorOp B a₀ b₀ (annihilateOp x p (annihilateOp y q u)) -
          annihilateOp x p (annihilateOp y q (blockFlavorOp B a₀ b₀ u)) := by abel
      rw [heq] at hadd; rw [hadd]; split_ifs <;> simp [sub_eq_add_neg, add_comm]
    simp only [bondSingletAnnihilate_def, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_smul, map_sub]
    rw [← smul_sub, sub_sub_sub_comm, hcomp i j hi hj c d φ, hcomp i j hi hj d c φ]
    split_ifs <;> simp only [smul_sub, smul_neg, smul_zero, sub_zero] <;> module
  rw [← sub_eq_zero, map_sum]; simp_rw [map_sum]; rw [← Finset.sum_sub_distrib]
  have hleib (c d : Fin N) :
      blockFlavorOp B a₀ b₀ (bondSingletCreate j k c d (bondSingletAnnihilate i j c d ψ)) -
        bondSingletCreate j k c d (bondSingletAnnihilate i j c d (blockFlavorOp B a₀ b₀ ψ)) =
      ((if b₀ = c then bondSingletCreate j k a₀ d (bondSingletAnnihilate i j c d ψ) else 0) +
       (if b₀ = d then bondSingletCreate j k c a₀ (bondSingletAnnihilate i j c d ψ) else 0)) -
      ((if a₀ = c then bondSingletCreate j k c d (bondSingletAnnihilate i j b₀ d ψ) else 0) +
       (if a₀ = d then bondSingletCreate j k c d (bondSingletAnnihilate i j c b₀ ψ) else 0)) := by
    have h1 := hc_cre c d (bondSingletAnnihilate i j c d ψ)
    have h2 := congr_arg (bondSingletCreate j k c d) (hc_ann c d ψ)
    rw [map_sub, map_sub] at h2
    have hadd := congr_arg₂ (· + ·) h1 h2
    have hcomb : (blockFlavorOp B a₀ b₀
          (bondSingletCreate j k c d (bondSingletAnnihilate i j c d ψ)) -
        bondSingletCreate j k c d (blockFlavorOp B a₀ b₀ (bondSingletAnnihilate i j c d ψ))) +
        (bondSingletCreate j k c d (blockFlavorOp B a₀ b₀ (bondSingletAnnihilate i j c d ψ)) -
        bondSingletCreate j k c d (bondSingletAnnihilate i j c d (blockFlavorOp B a₀ b₀ ψ))) =
        blockFlavorOp B a₀ b₀ (bondSingletCreate j k c d (bondSingletAnnihilate i j c d ψ)) -
        bondSingletCreate j k c d (bondSingletAnnihilate i j c d (blockFlavorOp B a₀ b₀ ψ)) := by
      abel
    rw [hcomb] at hadd; rw [hadd]
    split_ifs <;> simp only [map_zero, map_neg, neg_zero, add_zero, zero_add, sub_zero,
      zero_sub] <;> abel
  simp_rw [← Finset.sum_sub_distrib, hleib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ c : Fin N, ∑ d : Fin N,
      if b₀ = c then bondSingletCreate j k a₀ d (bondSingletAnnihilate i j c d ψ) else 0) =
      ∑ d : Fin N, bondSingletCreate j k a₀ d (bondSingletAnnihilate i j b₀ d ψ) := by
    rw [Finset.sum_eq_single b₀]
    · simp
    · intro c _ hcb; exact Finset.sum_eq_zero fun d _ ↦ by simp [hcb.symm]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  have hs2 : (∑ c : Fin N, ∑ d : Fin N,
      if b₀ = d then bondSingletCreate j k c a₀ (bondSingletAnnihilate i j c d ψ) else 0) =
      ∑ d : Fin N, bondSingletCreate j k a₀ d (bondSingletAnnihilate i j b₀ d ψ) := by
    rw [Finset.sum_comm, Finset.sum_eq_single b₀]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [ite_eq_left rfl, bondSingletCreate_swap_flavors, bondSingletAnnihilate_swap_flavors]
      simp
    · intro d _ hdb; exact Finset.sum_eq_zero fun c _ ↦ by simp [hdb.symm]
    · intro h; exact absurd (Finset.mem_univ b₀) h
  have hs3 : (∑ c : Fin N, ∑ d : Fin N,
      if a₀ = c then bondSingletCreate j k c d (bondSingletAnnihilate i j b₀ d ψ) else 0) =
      ∑ d : Fin N, bondSingletCreate j k a₀ d (bondSingletAnnihilate i j b₀ d ψ) := by
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro c _ hca; exact Finset.sum_eq_zero fun d _ ↦ by simp [hca.symm]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hs4 : (∑ c : Fin N, ∑ d : Fin N,
      if a₀ = d then bondSingletCreate j k c d (bondSingletAnnihilate i j c b₀ ψ) else 0) =
      ∑ d : Fin N, bondSingletCreate j k a₀ d (bondSingletAnnihilate i j b₀ d ψ) := by
    rw [Finset.sum_comm, Finset.sum_eq_single a₀]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [ite_eq_left rfl, bondSingletCreate_swap_flavors, bondSingletAnnihilate_swap_flavors]
      simp
    · intro d _ hda; exact Finset.sum_eq_zero fun c _ ↦ by simp [hda.symm]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  rw [hs1, hs2, hs3, hs4]; abel

/-- `blockFlavorOp B a₀ b₀` commutes with `singletHoppingOp K i j k` whenever `{i, j, k} ⊆ B`
or `{i, j, k} ∩ B = ∅`. -/
theorem blockFlavorOp_comm_singletHoppingOp [Fintype V] [LinearOrder V] (B : Finset V) (K : ℝ)
    {i j k : V} (hloc : (i ∈ B ∧ j ∈ B ∧ k ∈ B) ∨ (i ∉ B ∧ j ∉ B ∧ k ∉ B)) (a₀ b₀ : Fin N) :
    blockFlavorOp B a₀ b₀ ∘ₗ singletHoppingOp K i j k =
      singletHoppingOp K i j k ∘ₗ blockFlavorOp B a₀ b₀ := by
  have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have hrewrite :
      (∑ c : Fin N, ∑ d ∈ Finset.univ.filter (fun d : Fin N ↦ c < d),
        bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d) =
      (1 / 2 : ℝ) • ∑ c : Fin N, ∑ d : Fin N,
        bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d := by
    rw [← sum_strict_lt_double_bondSinglet, smul_smul, hhalf, one_smul]
  have hgutz (x : FockSpace V N) :
      blockFlavorOp B a₀ b₀ (gutzwillerProj x) = gutzwillerProj (blockFlavorOp B a₀ b₀ x) :=
    LinearMap.congr_fun (blockFlavorOp_comp_gutzwillerProj (V := V) (N := N) B a₀ b₀) x
  refine LinearMap.ext fun ψ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, singletHoppingOp_def,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hrewrite, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, map_smul]
  congr 2
  rw [hgutz, ← hgutz ψ]
  congr 1
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  rcases hloc with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
  · exact blockFlavorOp_comm_double_bondSinglet_mem hi hj hk a₀ b₀ (gutzwillerProj ψ)
  · rw [blockFlavorOp_def, LinearMap.sum_apply, LinearMap.sum_apply]
    simp_rw [map_sum]
    conv_rhs => arg 2; ext c; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvi : v ≠ i := fun h ↦ hi (h ▸ hv)
    have hvj : v ≠ j := fun h ↦ hj (h ▸ hv)
    have hvk : v ≠ k := fun h ↦ hk (h ▸ hv)
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [bondSingletCreate_def, bondSingletAnnihilate_def, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub]
    simp only [createOp_annihilateOp_comm_createOp_ne hvk,
      createOp_annihilateOp_comm_createOp_ne hvj,
      createOp_annihilateOp_comm_annihilateOp_ne hvi,
      createOp_annihilateOp_comm_annihilateOp_ne hvj]

/-- Swap the site occupations at `i` and `j` of a `SingleHoleState`. -/
@[expose] noncomputable def SingleHoleState.swapSites [DecidableEq V] (c : SingleHoleState V N)
    (i j : V) : SingleHoleState V N where
  occ k := c.occ (Equiv.swap i j k)
  unique_hole := by
    refine ⟨Equiv.swap i j c.hole, by simp, fun k hk ↦ ?_⟩
    exact (Equiv.swap i j).symm_apply_eq.mp (by simpa using c.eq_hole_of_occ_eq_none hk)

/-- Hole site of `c.swapSites i j`. -/
@[simp]
theorem SingleHoleState.hole_swapSites [DecidableEq V] (c : SingleHoleState V N) (i j : V) :
    (c.swapSites i j).hole = Equiv.swap i j c.hole :=
  ((c.swapSites i j).eq_hole_of_occ_eq_none (by simp [SingleHoleState.swapSites])).symm

/-- Occupation of `c.swapSites i j`. -/
@[simp]
theorem SingleHoleState.occ_swapSites [DecidableEq V] (c : SingleHoleState V N) (i j k : V) :
    (c.swapSites i j).occ k = c.occ (Equiv.swap i j k) := rfl

private lemma SingleHoleState.swapSites_setFlavor [DecidableEq V] (c : SingleHoleState V N)
    {i j v : V} (hv : v ≠ c.hole) (a : Fin N) :
    (c.setFlavor hv a).swapSites i j =
      (c.swapSites i j).setFlavor (v := Equiv.swap i j v) (by
        rw [SingleHoleState.hole_swapSites]
        exact (Equiv.swap i j).injective.ne hv) a := by
  classical
  refine SingleHoleState.ext (funext fun k ↦ ?_)
  simp only [SingleHoleState.occ_swapSites]
  by_cases hkw : Equiv.swap i j k = v
  · have hkv : k = Equiv.swap i j v := by
      rw [← hkw, Equiv.swap_apply_self]
    subst hkv
    rw [Equiv.swap_apply_self, SingleHoleState.occ_setFlavor_self,
      SingleHoleState.occ_setFlavor_self]
  · have hkv : k ≠ Equiv.swap i j v := fun h ↦ hkw (by rw [h, Equiv.swap_apply_self])
    rw [SingleHoleState.occ_setFlavor_of_ne _ _ hkw,
      SingleHoleState.occ_setFlavor_of_ne _ _ hkv, SingleHoleState.occ_swapSites]

private lemma SingleHoleState.toModeSet_swapSites [Fintype V] [LinearOrder V]
    (c : SingleHoleState V N) {i j : V} (hij : i ≠ j) {a b : Fin N}
    (hia : c.occ i = some a) (hjb : c.occ j = some b) :
    (c.swapSites i j).toModeSet = swapSiteModes i j a b c.toModeSet := by
  ext p
  simp only [SingleHoleState.mem_toModeSet, SingleHoleState.swapSites, swapSiteModes_def,
    Finset.mem_insert, Finset.mem_erase]
  by_cases hpi : (ofLex p).1 = i
  · have hp_ne_j : p ≠ modeIdx j a :=
      fun h ↦ hij (hpi.symm.trans (congr_arg (fun q ↦ (ofLex q).1) h))
    simp only [hpi, Equiv.swap_apply_left, hjb]
    refine ⟨fun h ↦ Or.inl (ofLex_inj.mp (Prod.ext hpi (Option.some.inj h.symm))), fun hor ↦ ?_⟩
    rcases hor with rfl | rfl | ⟨_, hne, hpS⟩
    · rfl
    · exact absurd rfl hp_ne_j
    · exact False.elim
        (hne (ofLex_inj.mp (Prod.ext hpi (Option.some.inj (hpS.symm.trans hia)))))
  · by_cases hpj : (ofLex p).1 = j
    · have hp_ne_i : p ≠ modeIdx i b :=
        fun h ↦ hij.symm (hpj.symm.trans (congr_arg (fun q ↦ (ofLex q).1) h))
      simp only [hpj, Equiv.swap_apply_right, hia]
      refine ⟨fun h ↦ Or.inr (Or.inl (ofLex_inj.mp (Prod.ext hpj (Option.some.inj h.symm)))),
        fun hor ↦ ?_⟩
      rcases hor with rfl | rfl | ⟨hne, _, hpS⟩
      · exact absurd rfl hp_ne_i
      · rfl
      · exact False.elim
          (hne (ofLex_inj.mp (Prod.ext hpj (Option.some.inj (hpS.symm.trans hjb)))))
    · simp only [Equiv.swap_apply_of_ne_of_ne hpi hpj]
      refine ⟨fun hp ↦ Or.inr (Or.inr ⟨fun h ↦ hpj (congr_arg (fun q ↦ (ofLex q).1) h),
          fun h ↦ hpi (congr_arg (fun q ↦ (ofLex q).1) h), hp⟩), fun hor ↦ ?_⟩
      rcases hor with rfl | rfl | ⟨_, _, hpS⟩
      · exact absurd rfl hpi
      · exact absurd rfl hpj
      · exact hpS

/-- Exact action of `heisenbergBondOp J i j` (`i ≠ j`) on a single-hole Fock basis vector
`fockBasis c.toModeSet`. -/
theorem heisenbergBondOp_fockBasis_singleHole [Fintype V] [LinearOrder V] (J : ℝ)
    {i j : V} (hij : i ≠ j) (c : SingleHoleState V N) :
    heisenbergBondOp J i j (fockBasis c.toModeSet) =
      if c.hole = i ∨ c.hole = j then 0
      else ((1 / 2 : ℝ) * J) •
        (fockBasis (c.swapSites i j).toModeSet - fockBasis c.toModeSet) := by
  have hsingle := c.isSingleHoleConfig_toModeSet.1
  have hnum (u : V) : siteNumOp u (fockBasis c.toModeSet) =
      if c.hole = u then 0 else fockBasis c.toModeSet := by
    rw [siteNumOp_fockBasis]
    by_cases hhu : c.hole = u
    · subst hhu
      have hemp : c.toModeSet.filter (fun p ↦ (ofLex p).1 = c.hole) = ∅ := by
        ext p; simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2; rw [h2, c.occ_hole] at h1; cases h1
      simp [hemp]
    · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne (Ne.symm hhu))
      have hsing : c.toModeSet.filter (fun p ↦ (ofLex p).1 = u) = {modeIdx u a} := by
        ext p; simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet, Finset.mem_singleton]
        refine ⟨fun ⟨h1, h2⟩ ↦
            ofLex_inj.mp (Prod.ext h2 (Option.some.inj ((h2 ▸ h1).symm.trans ha))),
          fun h ↦ ⟨by simp [h, ofLex_mode_fst, ofLex_mode_snd, ha], by simp [h, ofLex_mode_fst]⟩⟩
      simp [hhu, hsing]
  rw [heisenbergBondOp_def, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hnum j]
  by_cases hj : c.hole = j
  · simp [hj]
  · rw [ite_eq_right hj, hnum i]
    by_cases hi : c.hole = i
    · simp [hi]
    · rw [ite_eq_right hi, ite_eq_right (not_or.mpr ⟨hi, hj⟩), LinearMap.sub_apply,
        LinearMap.id_apply, siteFlavorSwapOp_fockBasis, ite_eq_right hij]
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne (Ne.symm hi))
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne (Ne.symm hj))
      have hfa : siteFlavorOpt c.toModeSet i = some a :=
        siteFlavorOpt_of_isSingleOccupancy hsingle
          (by simp [SingleHoleState.mem_toModeSet, ofLex_mode_fst, ofLex_mode_snd, ha])
      have hfb : siteFlavorOpt c.toModeSet j = some b :=
        siteFlavorOpt_of_isSingleOccupancy hsingle
          (by simp [SingleHoleState.mem_toModeSet, ofLex_mode_fst, ofLex_mode_snd, hb])
      change ((1 / 2 : ℝ) * J) •
        ((match siteFlavorOpt c.toModeSet i, siteFlavorOpt c.toModeSet j with
        | some a', some b' => fockBasis (swapSiteModes i j a' b' c.toModeSet)
        | _, _ => 0) - fockBasis c.toModeSet) = _
      rw [hfa, hfb]; dsimp only
      rw [c.toModeSet_swapSites hij ha hb]

private lemma heisenbergBondOp_zero_of_not_singleHole_site [Fintype V] [LinearOrder V] (J : ℝ)
    {i j : V} (hij : i ≠ j) {c : SingleHoleState V N} (hc : c.hole = i ∨ c.hole = j) :
    heisenbergBondOp J i j (fockBasis c.toModeSet) = 0 := by
  rw [heisenbergBondOp_fockBasis_singleHole J hij c, ite_eq_left hc]

/-- `blockFlavorOp B a₀ b₀` (`a₀ ≠ b₀`) commutes with `heisenbergBondOp J i j` on
`SingleHoleSubspace` whenever `(i ∈ B ∧ j ∈ B) ∨ (i ∉ B ∧ j ∉ B)`. -/
theorem blockFlavorOp_comm_heisenbergBondOp_singleHole [Fintype V] [LinearOrder V] (B : Finset V)
    (J : ℝ) {i j : V} (hij : i ≠ j) (hloc : (i ∈ B ∧ j ∈ B) ∨ (i ∉ B ∧ j ∉ B))
    {a₀ b₀ : Fin N} (hab : a₀ ≠ b₀) {ψ : FockSpace V N}
    (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    blockFlavorOp B a₀ b₀ (heisenbergBondOp J i j ψ) =
      heisenbergBondOp J i j (blockFlavorOp B a₀ b₀ ψ) := by
  classical
  refine Submodule.span_induction (p := fun x _ ↦
      blockFlavorOp B a₀ b₀ (heisenbergBondOp J i j x) =
        heisenbergBondOp J i j (blockFlavorOp B a₀ b₀ x))
    ?_ (by simp) (fun _ _ _ _ hx hy ↦ by simp only [map_add, hx, hy])
    (fun r _ _ hx ↦ by simp only [map_smul, hx]) hψ
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS
  have hfl (st : SingleHoleState V N) :
      blockFlavorOp B a₀ b₀ (fockBasis st.toModeSet) =
        ∑ v ∈ B, if hv : st.occ v = some b₀ then
          fockBasis (st.setFlavor (st.ne_hole_of_occ_eq_some hv) a₀).toModeSet else 0 := by
    rw [blockFlavorOp_def, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact createOp_annihilateOp_same_site st v hab
  rw [heisenbergBondOp_fockBasis_singleHole J hij c]
  by_cases hhole : c.hole = i ∨ c.hole = j
  · rw [ite_eq_left hhole, map_zero, hfl c, map_sum]
    symm; refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hv
    · refine heisenbergBondOp_zero_of_not_singleHole_site J hij ?_
      rwa [SingleHoleState.hole_setFlavor]
    · exact map_zero _
  · rw [ite_eq_right hhole, map_smul, map_sub, hfl (c.swapSites i j), hfl c, map_sum]
    have hbij : ∀ v ∈ B, Equiv.swap i j v ∈ B := fun v hv ↦ by
      rcases hloc with ⟨hiB, hjB⟩ | ⟨hiB, hjB⟩
      · by_cases hvi : v = i; · simp [hvi, hjB]
        · by_cases hvj : v = j; · simp [hvj, hiB]
          · simp [Equiv.swap_apply_of_ne_of_ne hvi hvj, hv]
      · by_cases hvi : v = i; · exact absurd (hvi ▸ hv) hiB
        · by_cases hvj : v = j; · exact absurd (hvj ▸ hv) hjB
          · simp [Equiv.swap_apply_of_ne_of_ne hvi hvj, hv]
    have hswap_sum :
        (∑ v ∈ B, if hv : (c.swapSites i j).occ v = some b₀ then
          fockBasis ((c.swapSites i j).setFlavor
            ((c.swapSites i j).ne_hole_of_occ_eq_some hv) a₀).toModeSet else 0) =
        ∑ v ∈ B, if hv : c.occ v = some b₀ then
          fockBasis ((c.setFlavor (c.ne_hole_of_occ_eq_some hv) a₀).swapSites i j).toModeSet
        else 0 := by
      refine Finset.sum_bij (fun v _ ↦ Equiv.swap i j v) hbij
        (fun _ _ _ _ h ↦ (Equiv.swap i j).injective h)
        (fun v hv ↦ ⟨Equiv.swap i j v, hbij v hv, by simp⟩) (fun v _ ↦ ?_)
      by_cases hv : c.occ (Equiv.swap i j v) = some b₀
      · have hv' : (c.swapSites i j).occ v = some b₀ := hv
        rw [dite_eq_left hv', dite_eq_left hv]
        congr 2
        refine SingleHoleState.ext (funext fun k ↦ ?_)
        by_cases hkv : k = v
        · subst hkv
          rw [SingleHoleState.occ_setFlavor_self, SingleHoleState.occ_swapSites,
            SingleHoleState.occ_setFlavor_self]
        · have hkv' : Equiv.swap i j k ≠ Equiv.swap i j v :=
            (Equiv.swap i j).injective.ne hkv
          rw [SingleHoleState.occ_setFlavor_of_ne _ _ hkv, SingleHoleState.occ_swapSites,
            SingleHoleState.occ_swapSites, SingleHoleState.occ_setFlavor_of_ne _ _ hkv']
      · have hv' : (c.swapSites i j).occ v ≠ some b₀ := hv
        rw [dite_eq_right hv', dite_eq_right hv]
    rw [hswap_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · have hhole' : ¬ ((c.setFlavor (c.ne_hole_of_occ_eq_some hv) a₀).hole = i ∨
          (c.setFlavor (c.ne_hole_of_occ_eq_some hv) a₀).hole = j) := by
        rwa [SingleHoleState.hole_setFlavor]
      rw [heisenbergBondOp_fockBasis_singleHole J hij _, ite_eq_right hhole']
    · simp

end BlockSymmetry

/-! ### 2. Global `SU(N)` & `S_N` invariance and single-hole basis actions of `tjOp` -/

section TJSymmetryAndBasis

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

private lemma flavorRaiseLower_eq_blockFlavorOp_univ (a b : Fin N) :
    flavorRaiseLower (V := V) a b = blockFlavorOp Finset.univ a b := rfl

/-- Global flavor operators `flavorRaiseLower a b` (`a ≠ b`) commute with `tjOp G params` on
`SingleHoleSubspace`. -/
theorem flavorRaiseLower_comm_tjOp_singleHole (G : SimpleGraph V) (params : TJParams G)
    {a b : Fin N} (hab : a ≠ b) {ψ : FockSpace V N}
    (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    flavorRaiseLower a b (tjOp G params ψ) = tjOp G params (flavorRaiseLower a b ψ) := by
  rw [tjOp_def, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.add_apply, map_add, map_add,
    ← LinearMap.comp_apply (f := flavorRaiseLower a b) (g := hubbardOp G params.toHubbardParams),
    flavorRaiseLower_comp_hubbardOp G params.toHubbardParams a b, LinearMap.comp_apply]
  congr 1
  · congr 1
    rw [totalHeisenbergOp_def, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    congr 1
    simp only [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hadj
    · rw [flavorRaiseLower_eq_blockFlavorOp_univ]
      exact blockFlavorOp_comm_heisenbergBondOp_singleHole Finset.univ (params.J i j)
        (G.ne_of_adj hadj) (Or.inl ⟨Finset.mem_univ i, Finset.mem_univ j⟩) hab hψ
    · simp
  · rw [totalSingletHoppingOp_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hw
    · rw [flavorRaiseLower_eq_blockFlavorOp_univ]
      exact LinearMap.congr_fun (blockFlavorOp_comm_singletHoppingOp Finset.univ (params.K i j k)
        (Or.inl ⟨Finset.mem_univ i, Finset.mem_univ j, Finset.mem_univ k⟩) a b) ψ
    · simp

private def permMode' (π : Equiv.Perm (Fin N)) (p : V ×ₗ Fin N) : V ×ₗ Fin N :=
  toLex ((ofLex p).1, π (ofLex p).2)

omit [Fintype V] [LinearOrder V] in
private lemma permMode'_inj (π : Equiv.Perm (Fin N)) : Function.Injective (permMode' (V := V) π) :=
  fun _ _ h ↦ ofLex_inj.mp (Prod.ext (congr_arg (fun r ↦ (ofLex r).1) h)
    (π.injective (congr_arg (fun r ↦ (ofLex r).2) h)))

private lemma flavorPermOp_fockBasis_aux (π : Equiv.Perm (Fin N)) (S : Finset (V ×ₗ Fin N)) :
    ∃ ε : ℝ, (IsSingleOccupancy S → ε = 1) ∧
      flavorPermOp π (fockBasis S) = ε • fockBasis (S.image (permMode' π)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ ↦ rfl, by simp [fockBasis_empty, vacuum_def]⟩
  | @insert p T hp ih =>
    obtain ⟨ε, hε_s, hT⟩ := ih; have hcre := createOp_fockBasis (ofLex p).1 (ofLex p).2 T
    rw [show modeIdx (ofLex p).1 (ofLex p).2 = p from rfl, ite_eq_right hp] at hcre
    have hstep := congr_arg (fun ψ ↦ ((-1 : ℝ) ^ (T.filter (· < p)).card) • flavorPermOp π ψ) hcre
    have hnot' : permMode' π p ∉ T.image (permMode' π) := fun h ↦ by
      obtain ⟨q, hqT, hqp⟩ := Finset.mem_image.mp h; exact hp ((permMode'_inj π hqp) ▸ hqT)
    rw [map_smul, smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_smul,
      flavorPermOp_createOp, hT, map_smul, createOp_fockBasis,
      show modeIdx (ofLex p).1 (π (ofLex p).2) = permMode' π p from rfl,
      ite_eq_right hnot', smul_smul, smul_smul, ← Finset.image_insert] at hstep
    refine ⟨_, fun hS ↦ ?_, hstep.symm⟩
    have hT_s : IsSingleOccupancy T := fun v ↦ (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_insert p T))).trans (hS v)
    rw [Finset.filter_image, Finset.card_image_of_injective _ (permMode'_inj π),
      show T.filter (fun r ↦ permMode' π r < permMode' π p) = T.filter (· < p) by
        refine Finset.filter_congr fun r hr ↦ ?_
        have hne : (ofLex r).1 ≠ (ofLex p).1 := fun h1 ↦ hp (Finset.card_le_one.mp
          (hS (ofLex p).1) r (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hr, h1⟩)
          p (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩) ▸ hr)
        have hrp : r < p ↔ (ofLex r).1 < (ofLex p).1 ∨
            (ofLex r).1 = (ofLex p).1 ∧ (ofLex r).2 < (ofLex p).2 := by
          rw [← toLex_ofLex r, ← toLex_ofLex p]; exact Prod.Lex.toLex_lt_toLex
        simp only [permMode', Prod.Lex.toLex_lt_toLex, hrp, hne, false_and, or_false],
      hε_s hT_s, mul_one, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]

private lemma flavorPermOp_fockBasis_of_isSingleOccupancy (π : Equiv.Perm (Fin N))
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleOccupancy S) :
    flavorPermOp π (fockBasis S) = fockBasis (S.image (permMode' π)) := by
  obtain ⟨ε, hε, h⟩ := flavorPermOp_fockBasis_aux π S
  rw [h, hε hS, one_smul]

private lemma flavorPermOp_gutzwillerProj (π : Equiv.Perm (Fin N)) (ψ : FockSpace V N) :
    flavorPermOp π (gutzwillerProj ψ) = gutzwillerProj (flavorPermOp π ψ) := by
  classical
  have hext : (flavorPermOp π).toLinearMap ∘ₗ gutzwillerProj (V := V) (N := N) =
      gutzwillerProj (V := V) (N := N) ∘ₗ (flavorPermOp π).toLinearMap := by
    refine fockBasis.ext fun S ↦ ?_
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    obtain ⟨ε, _, hε⟩ := flavorPermOp_fockBasis_aux π S
    have hocc_iff : IsSingleOccupancy (S.image (permMode' π)) ↔ IsSingleOccupancy S := by
      refine forall_congr' fun u ↦ ?_
      have hcard : ((S.image (permMode' π)).filter (fun p ↦ (ofLex p).1 = u)).card =
          (S.filter (fun p ↦ (ofLex p).1 = u)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ (permMode'_inj π)]; rfl
      rw [hcard]
    rw [gutzwillerProj_fockBasis]
    by_cases hS : IsSingleOccupancy S
    · rw [ite_eq_left hS, hε, map_smul, gutzwillerProj_fockBasis, ite_eq_left (hocc_iff.mpr hS)]
    · rw [ite_eq_right hS, map_zero, hε, map_smul, gutzwillerProj_fockBasis,
        ite_eq_right (fun h ↦ hS (hocc_iff.mp h)), smul_zero]
  exact LinearMap.congr_fun hext ψ

/-- Global flavor permutation operators `flavorPermOp π` commute with `tjOp G params` on
`SingleHoleSubspace`. -/
theorem flavorPermOp_tjOp_singleHole (G : SimpleGraph V) (params : TJParams G)
    (π : Equiv.Perm (Fin N)) {ψ : FockSpace V N}
    (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    flavorPermOp π (tjOp G params ψ) = tjOp G params (flavorPermOp π ψ) := by
  have hc_heis (u w : V) (huw : u ≠ w) (J : ℝ) :
      flavorPermOp π (heisenbergBondOp J u w ψ) =
        heisenbergBondOp J u w (flavorPermOp π ψ) := by
    refine Submodule.span_induction (p := fun x _ ↦
        flavorPermOp π (heisenbergBondOp J u w x) =
          heisenbergBondOp J u w (flavorPermOp π x))
      ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp only [map_add, ha, hb])
      (fun r _ _ ha ↦ by simp only [map_smul, ha]) hψ
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS
    let cπ : SingleHoleState V N :=
      { occ := fun v ↦ (c.occ v).map π
        unique_hole := ⟨c.hole, by simp, fun v hv ↦ c.eq_hole_of_occ_eq_none (by simpa using hv)⟩ }
    have hcπ_hole : cπ.hole = c.hole :=
      (cπ.eq_hole_of_occ_eq_none (by simp [cπ])).symm
    have hset_eq : c.toModeSet.image (permMode' π) = cπ.toModeSet := by
      ext p; simp only [Finset.mem_image, SingleHoleState.mem_toModeSet, cπ]
      refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦ ⟨toLex ((ofLex p).1, π.symm (ofLex p).2), ?_, ?_⟩⟩
      · subst hqp; simp [permMode', hq]
      · cases h : c.occ (ofLex p).1 with
        | none => rw [h] at hp; cases hp
        | some b =>
          rw [h] at hp; simp only [Option.map_some, Option.some.injEq] at hp
          simpa [← hp] using h
      · exact ofLex_inj.mp (Prod.ext rfl (π.apply_symm_apply _))
    have himg : flavorPermOp π (fockBasis c.toModeSet) = fockBasis cπ.toModeSet := by
      rw [← hset_eq]; exact flavorPermOp_fockBasis_of_isSingleOccupancy π hS.1
    have hswap_img : (c.swapSites u w).toModeSet.image (permMode' π) =
        (cπ.swapSites u w).toModeSet := by
      ext p; simp only [Finset.mem_image, SingleHoleState.mem_toModeSet,
        SingleHoleState.occ_swapSites, cπ]
      refine ⟨fun ⟨q, hq, hqp⟩ ↦ ?_, fun hp ↦ ⟨toLex ((ofLex p).1, π.symm (ofLex p).2), ?_, ?_⟩⟩
      · subst hqp; simp [permMode', hq]
      · cases h : c.occ (Equiv.swap u w (ofLex p).1) with
        | none => rw [h] at hp; cases hp
        | some b =>
          rw [h] at hp; simp only [Option.map_some, Option.some.injEq] at hp
          simpa [← hp] using h
      · exact ofLex_inj.mp (Prod.ext rfl (π.apply_symm_apply _))
    rw [heisenbergBondOp_fockBasis_singleHole J huw c, himg,
      heisenbergBondOp_fockBasis_singleHole J huw cπ, hcπ_hole]
    by_cases hhole : c.hole = u ∨ c.hole = w
    · rw [ite_eq_left hhole, ite_eq_left hhole, map_zero]
    · have hc_swap_occ := (c.swapSites u w).isSingleHoleConfig_toModeSet.1
      rw [ite_eq_right hhole, ite_eq_right hhole, map_smul, map_sub, himg,
        flavorPermOp_fockBasis_of_isSingleOccupancy π hc_swap_occ, hswap_img]
  rw [tjOp_def, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    map_add, map_add, flavorPermOp_hubbardOp G params.toHubbardParams π ψ]
  congr 1
  · congr 1
    rw [totalHeisenbergOp_def, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    congr 1
    simp only [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hadj
    · exact hc_heis i j (G.ne_of_adj hadj) (params.J i j)
    · simp
  · rw [totalSingletHoppingOp_def, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hw
    · rw [singletHoppingOp_def, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        flavorPermOp_gutzwillerProj, ← flavorPermOp_gutzwillerProj π ψ]
      congr 2
      have hhalf : (1 / 2 : ℝ) * 2 = 1 := by norm_num
      have hrewrite :
          (∑ c : Fin N, ∑ d ∈ Finset.univ.filter (fun d : Fin N ↦ c < d),
            bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d) =
          (1 / 2 : ℝ) • ∑ c : Fin N, ∑ d : Fin N,
            bondSingletCreate (V := V) j k c d ∘ₗ bondSingletAnnihilate i j c d := by
        rw [← sum_strict_lt_double_bondSinglet, smul_smul, hhalf, one_smul]
      have hrw := LinearMap.congr_fun hrewrite (gutzwillerProj ψ)
      have hrw' := LinearMap.congr_fun hrewrite (flavorPermOp π (gutzwillerProj ψ))
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hrw hrw' ⊢
      rw [hrw, hrw', map_smul]
      congr 1
      have hterm_perm (c d : Fin N) (φ : FockSpace V N) :
          flavorPermOp π (bondSingletCreate j k c d (bondSingletAnnihilate i j c d φ)) =
            bondSingletCreate j k (π c) (π d)
              (bondSingletAnnihilate i j (π c) (π d) (flavorPermOp π φ)) := by
        simp only [bondSingletCreate_def, bondSingletAnnihilate_def, LinearMap.smul_apply,
          LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub,
          flavorPermOp_createOp, flavorPermOp_annihilateOp]
      simp only [map_sum, hterm_perm]
      rw [Finset.sum_congr rfl fun c _ ↦ Equiv.sum_comp π (fun d ↦
        bondSingletCreate j k (π c) d (bondSingletAnnihilate i j (π c) d
          (flavorPermOp π (gutzwillerProj ψ)))),
        Equiv.sum_comp π (fun c ↦ ∑ d : Fin N,
          bondSingletCreate j k c d (bondSingletAnnihilate i j c d
            (flavorPermOp π (gutzwillerProj ψ))))]
    · simp

private lemma gutzwillerProj_createOp_eq_zero_of_occ (k : V) (y : Fin N)
    {T : Finset (V ×ₗ Fin N)} {γ : Fin N} (hγ : modeIdx k γ ∈ T) :
    gutzwillerProj (createOp k y (fockBasis T)) = 0 := by
  classical
  rw [createOp_fockBasis]
  by_cases hy : modeIdx k y ∈ T
  · rw [ite_eq_left hy, map_zero]
  · rw [ite_eq_right hy, map_smul, gutzwillerProj_fockBasis, ite_eq_right, smul_zero]
    intro hocc
    have hcard : 2 ≤ ((insert (modeIdx k y) T).filter (fun p ↦ (ofLex p).1 = k)).card := by
      have hne : modeIdx k y ≠ modeIdx k γ := fun heq ↦ hy (heq ▸ hγ)
      have hsub : ({modeIdx k y, modeIdx k γ} : Finset (V ×ₗ Fin N)) ⊆
          (insert (modeIdx k y) T).filter (fun p ↦ (ofLex p).1 = k) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hγ, rfl⟩
      exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
    have h1 := hocc k
    omega

/-- Vanishing of `singletHoppingOp K i j k (fockBasis S)` on a single-occupancy configuration `S`
whenever the target site `k` is already occupied (`siteFlavorOpt S k ≠ none`). -/
theorem singletHoppingOp_fockBasis_eq_zero_of_occ (K : ℝ) {i j k : V} (hjk : j ≠ k)
    (hik : i ≠ k) {S : Finset (V ×ₗ Fin N)} (hS : IsSingleOccupancy S)
    (hk_occ : siteFlavorOpt S k ≠ none) :
    singletHoppingOp K i j k (fockBasis S) = 0 := by
  classical
  obtain ⟨γ, hγ_opt⟩ := Option.ne_none_iff_exists'.mp hk_occ
  have hγ : modeIdx k γ ∈ S := mem_of_siteFlavorOpt_eq_some hγ_opt
  have hquad (x y x' y' : Fin N) :
      gutzwillerProj (createOp k y (createOp j x (annihilateOp i x' (annihilateOp j y'
        (fockBasis S))))) = 0 := by
    rw [annihilateOp_fockBasis]; split_ifs with h1; swap; · simp
    rw [map_smul, annihilateOp_fockBasis]; split_ifs with h2; swap; · simp
    rw [smul_smul, map_smul, createOp_fockBasis]; split_ifs with h3; · simp
    rw [smul_smul, map_smul, map_smul, gutzwillerProj_createOp_eq_zero_of_occ k y, smul_zero]
    refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun heq ↦ hik
      (congr_arg (fun p ↦ (ofLex p).1) heq).symm, Finset.mem_erase.mpr ⟨fun heq ↦ hjk
      (congr_arg (fun p ↦ (ofLex p).1) heq).symm, hγ⟩⟩)
  rw [singletHoppingOp_def, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    gutzwillerProj_fockBasis, ite_eq_left hS, LinearMap.sum_apply, map_sum]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  simp only [bondSingletCreate_def, bondSingletAnnihilate_def, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub, hquad, smul_zero, sub_self]

/-- On a single-hole configuration `c` with distinct sites `i, j, k`,
`singletHoppingOp K i j k (fockBasis c.toModeSet)` vanishes unless `c.hole = k`, in which case it
lies in the span of the two single-hole states with hole moved to `i`. -/
theorem singletHoppingOp_fockBasis_singleHole_span (K : ℝ) {i j k : V} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (c : SingleHoleState V N) :
    (c.hole ≠ k → singletHoppingOp K i j k (fockBasis c.toModeSet) = 0) ∧
    (∀ hk : c.hole = k,
      let hocc : c.occ i ≠ none := c.occ_ne_none_of_ne (fun h ↦ hik (h.trans hk))
      let c₁ := c.hop hocc hk
      let c₂ := c₁.swapSites j k
      ∃ r₁ r₂ : ℝ,
        singletHoppingOp K i j k (fockBasis c.toModeSet) =
          r₁ • fockBasis c₁.toModeSet + r₂ • fockBasis c₂.toModeSet) := by
  classical
  refine ⟨fun hne ↦ ?_, fun hk ↦ ?_⟩
  · refine singletHoppingOp_fockBasis_eq_zero_of_occ K hjk hik c.isSingleHoleConfig_toModeSet.1 ?_
    obtain ⟨γ, hγ⟩ := Option.ne_none_iff_exists'.mp (c.occ_ne_none_of_ne (fun h ↦ hne h.symm))
    rw [siteFlavorOpt_of_isSingleOccupancy c.isSingleHoleConfig_toModeSet.1
      ((SingleHoleState.mem_toModeSet c _).mpr hγ)]
    exact Option.some_ne_none γ
  · have hi_ne : c.occ i ≠ none := c.occ_ne_none_of_ne (fun h ↦ hik (h.trans hk))
    have hj_ne : c.occ j ≠ none := c.occ_ne_none_of_ne (fun h ↦ hjk (h.trans hk))
    obtain ⟨α, hα⟩ := Option.ne_none_iff_exists'.mp hi_ne
    obtain ⟨β, hβ⟩ := Option.ne_none_iff_exists'.mp hj_ne
    let c₁ := c.hop hi_ne hk
    let c₂ := c₁.swapSites j k
    have hc₁_j : c₁.occ j = some β := by
      rw [c.occ_hop_of_ne hi_ne hk hjk hij.symm, hβ]
    have hc₁_k : c₁.occ k = some α := by
      rw [c.occ_hop_target hi_ne hk, hα]
    have hc₁_set : c₁.toModeSet =
        insert (modeIdx k α) (insert (modeIdx j β)
          ((c.toModeSet.erase (modeIdx j β)).erase (modeIdx i α))) := by
      rw [c.toModeSet_hop hα hk]
      ext p; simp only [Finset.mem_insert, Finset.mem_erase, SingleHoleState.mem_toModeSet]
      by_cases hpj : p = modeIdx j β
      · subst hpj
        have hp_ne_i : modeIdx j β ≠ modeIdx i α :=
          fun h ↦ hij.symm (congr_arg (fun q ↦ (ofLex q).1) h)
        have hp_ne_k : modeIdx j β ≠ modeIdx k α :=
          fun h ↦ hjk (congr_arg (fun q ↦ (ofLex q).1) h)
        simp [ofLex_mode_fst, ofLex_mode_snd, hp_ne_i, hp_ne_k, hβ]
      · simp [hpj]
    have hc₂_set : c₂.toModeSet =
        insert (modeIdx k β) (insert (modeIdx j α)
          ((c.toModeSet.erase (modeIdx j β)).erase (modeIdx i α))) := by
      have heq := c₁.toModeSet_swapSites hjk hc₁_j hc₁_k
      rw [hc₁_set] at heq; rw [heq, swapSiteModes_def]
      ext p; simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨hnekα, hnejβ, rfl | rfl | ⟨h1, h2, hS⟩⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact absurd rfl hnekα
        · exact absurd rfl hnejβ
        · exact Or.inr (Or.inr ⟨h1, h2, hS⟩)
      · rintro (rfl | rfl | ⟨h1, h2, hS⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · by_cases hp_kα : p = modeIdx k α
          · subst hp_kα; exfalso
            have hm := (SingleHoleState.mem_toModeSet c _).mp hS
            rw [ofLex_mode_fst, ← hk, c.occ_hole] at hm; cases hm
          · by_cases hp_jβ : p = modeIdx j β
            · exact absurd hp_jβ h2
            · exact Or.inr (Or.inr ⟨hp_kα, hp_jβ, Or.inr (Or.inr ⟨h1, h2, hS⟩)⟩)
    have hterm (x y x' y' : Fin N) (hxy : (x = α ∧ y = β) ∨ (x = β ∧ y = α)) :
        ∃ a₁ a₂ : ℝ, gutzwillerProj (createOp k y (createOp j x
          (annihilateOp i x' (annihilateOp j y' (fockBasis c.toModeSet))))) =
          a₁ • fockBasis c₁.toModeSet + a₂ • fockBasis c₂.toModeSet := by
      by_cases hy' : y' = β; swap
      · have hnot : modeIdx j y' ∉ c.toModeSet := fun hm ↦ by
          rw [SingleHoleState.mem_toModeSet, ofLex_mode_fst, ofLex_mode_snd, hβ] at hm
          exact hy' (Option.some.inj hm).symm
        rw [annihilateOp_fockBasis, ite_eq_right hnot, map_zero, map_zero, map_zero, map_zero]
        exact ⟨0, 0, by simp⟩
      subst y'
      by_cases hx' : x' = α; swap
      · have hnot : modeIdx i x' ∉ c.toModeSet.erase (modeIdx j β) := fun hm ↦ by
          have hm' := (SingleHoleState.mem_toModeSet c _).mp (Finset.mem_of_mem_erase hm)
          rw [ofLex_mode_fst, ofLex_mode_snd, hα] at hm'; exact hx' (Option.some.inj hm').symm
        rw [annihilateOp_fockBasis,
          ite_eq_left ((SingleHoleState.mem_toModeSet c (modeIdx j β)).mpr hβ),
          map_smul, annihilateOp_fockBasis, ite_eq_right hnot, smul_zero, map_zero, map_zero,
          map_zero]
        exact ⟨0, 0, by simp⟩
      subst x'
      rw [annihilateOp_fockBasis,
        ite_eq_left ((SingleHoleState.mem_toModeSet c (modeIdx j β)).mpr hβ),
        map_smul, annihilateOp_fockBasis, ite_eq_left (Finset.mem_erase.mpr
          ⟨fun h ↦ hij (congr_arg (fun p ↦ (ofLex p).1) h),
            (SingleHoleState.mem_toModeSet c (modeIdx i α)).mpr hα⟩),
        smul_smul, map_smul, createOp_fockBasis]
      have hjx_not : modeIdx j x ∉ (c.toModeSet.erase (modeIdx j β)).erase (modeIdx i α) := by
        intro hm
        have hm' := (SingleHoleState.mem_toModeSet c _).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
        rw [ofLex_mode_fst, hβ] at hm'
        exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm))
          (ofLex_inj.mp (Prod.ext rfl (Option.some.inj hm').symm))
      rw [ite_eq_right hjx_not, smul_smul, map_smul, createOp_fockBasis]
      have hky_not : modeIdx k y ∉ insert (modeIdx j x)
          ((c.toModeSet.erase (modeIdx j β)).erase (modeIdx i α)) := by
        intro hm; simp only [Finset.mem_insert, Finset.mem_erase] at hm
        rcases hm with h1 | ⟨_, _, h3⟩
        · exact hjk (congr_arg (fun p ↦ (ofLex p).1) h1).symm
        · have hm' := (SingleHoleState.mem_toModeSet c _).mp h3
          rw [ofLex_mode_fst, ← hk, c.occ_hole] at hm'; cases hm'
      rw [ite_eq_right hky_not, smul_smul, map_smul, gutzwillerProj_fockBasis]
      have hsingle_new : IsSingleOccupancy (insert (modeIdx k y) (insert (modeIdx j x)
          ((c.toModeSet.erase (modeIdx j β)).erase (modeIdx i α)))) := by
        intro u
        by_cases huk : u = k
        · subst u
          refine (Finset.card_le_card (t := {modeIdx k y}) fun p hp ↦ ?_).trans (by simp)
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
            at hp ⊢
          rcases hp.1 with rfl | rfl | ⟨_, _, hS⟩
          · rfl
          · exact absurd (by simpa [ofLex_mode_fst] using hp.2) hjk
          · have hm' := (SingleHoleState.mem_toModeSet c _).mp hS
            rw [hp.2, ← hk, c.occ_hole] at hm'; cases hm'
        · by_cases huj : u = j
          · subst u
            refine (Finset.card_le_card (t := {modeIdx j x}) fun p hp ↦ ?_).trans (by simp)
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
              at hp ⊢
            rcases hp.1 with rfl | rfl | ⟨_, hnp, hS⟩
            · exact absurd (by simpa [ofLex_mode_fst] using hp.2) hjk.symm
            · rfl
            · have hm' := (SingleHoleState.mem_toModeSet c _).mp hS
              rw [hp.2, hβ] at hm'
              exact absurd (ofLex_inj.mp (Prod.ext hp.2 (Option.some.inj hm').symm)) hnp
          · refine (Finset.card_le_card fun p hp ↦ ?_).trans
              (c.isSingleHoleConfig_toModeSet.1 u)
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hp ⊢
            rcases hp.1 with rfl | rfl | ⟨_, _, hS⟩
            · exact absurd (by simpa [ofLex_mode_fst] using hp.2.symm) huk
            · exact absurd (by simpa [ofLex_mode_fst] using hp.2.symm) huj
            · exact ⟨hS, hp.2⟩
      rw [ite_eq_left hsingle_new]
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← hc₂_set]; exact ⟨0, _, by rw [zero_smul ℝ (fockBasis c₁.toModeSet), zero_add]⟩
      · rw [← hc₁_set]; exact ⟨_, 0, by rw [zero_smul ℝ (fockBasis c₂.toModeSet), add_zero]⟩
    have hann_zero : ∀ x' y' : Fin N, ¬ (x' = α ∧ y' = β) →
        annihilateOp i x' (annihilateOp j y' (fockBasis c.toModeSet)) = 0 := by
      intro x' y' hne
      by_cases hy' : y' = β
      · subst y'
        have hx' : x' ≠ α := fun h ↦ hne ⟨h, rfl⟩
        have hnot : modeIdx i x' ∉ c.toModeSet.erase (modeIdx j β) := fun hm ↦ by
          have hm' := (SingleHoleState.mem_toModeSet c _).mp (Finset.mem_of_mem_erase hm)
          rw [ofLex_mode_fst, ofLex_mode_snd, hα] at hm'; exact hx' (Option.some.inj hm').symm
        rw [annihilateOp_fockBasis,
          ite_eq_left ((SingleHoleState.mem_toModeSet c (modeIdx j β)).mpr hβ),
          map_smul, annihilateOp_fockBasis, ite_eq_right hnot, smul_zero]
      · have hnot : modeIdx j y' ∉ c.toModeSet := fun hm ↦ by
          rw [SingleHoleState.mem_toModeSet, ofLex_mode_fst, ofLex_mode_snd, hβ] at hm
          exact hy' (Option.some.inj hm).symm
        rw [annihilateOp_fockBasis, ite_eq_right hnot, map_zero]
    have hpair (a b : Fin N) :
        ∃ r₁ r₂ : ℝ, gutzwillerProj (bondSingletCreate j k a b
          (bondSingletAnnihilate i j a b (fockBasis c.toModeSet))) =
          r₁ • fockBasis c₁.toModeSet + r₂ • fockBasis c₂.toModeSet := by
      by_cases hab : (a = α ∧ b = β) ∨ (a = β ∧ b = α)
      · have hab' : (b = α ∧ a = β) ∨ (b = β ∧ a = α) :=
          hab.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)
        obtain ⟨u₁, u₂, hu⟩ := hterm a b a b hab
        obtain ⟨v₁, v₂, hv⟩ := hterm a b b a hab
        obtain ⟨w₁, w₂, hw⟩ := hterm b a a b hab'
        obtain ⟨z₁, z₂, hz⟩ := hterm b a b a hab'
        simp only [bondSingletCreate_def, bondSingletAnnihilate_def, LinearMap.smul_apply,
          LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub]
        rw [hu, hv, hw, hz]
        refine ⟨(1 / Real.sqrt 2 : ℝ) * ((1 / Real.sqrt 2 : ℝ) * ((u₁ - v₁) - (w₁ - z₁))),
          (1 / Real.sqrt 2 : ℝ) * ((1 / Real.sqrt 2 : ℝ) * ((u₂ - v₂) - (w₂ - z₂))), ?_⟩
        module
      · have h1 : ¬ (a = α ∧ b = β) := fun h ↦ hab (Or.inl h)
        have h2 : ¬ (b = α ∧ a = β) := fun h ↦ hab (Or.inr ⟨h.2, h.1⟩)
        simp only [bondSingletAnnihilate_def, LinearMap.smul_apply, LinearMap.sub_apply,
          LinearMap.comp_apply]
        rw [hann_zero a b h1, hann_zero b a h2, sub_self, smul_zero, map_zero, map_zero]
        exact ⟨0, 0, by simp⟩
    have hsum_span : ∀ {ι : Type} (s : Finset ι) (f : ι → FockSpace V N),
        (∀ x ∈ s, ∃ r₁ r₂ : ℝ, f x = r₁ • fockBasis c₁.toModeSet + r₂ • fockBasis c₂.toModeSet) →
        ∃ r₁ r₂ : ℝ, ∑ x ∈ s, f x = r₁ • fockBasis c₁.toModeSet + r₂ • fockBasis c₂.toModeSet := by
      intro ι s f hf
      induction s using Finset.induction_on with
      | empty => exact ⟨0, 0, by simp⟩
      | @insert x s hx ih =>
        obtain ⟨a₁, a₂, ha⟩ := hf x (Finset.mem_insert_self _ _)
        obtain ⟨b₁, b₂, hb⟩ := ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)
        rw [Finset.sum_insert hx, ha, hb]
        exact ⟨a₁ + b₁, a₂ + b₂, by module⟩
    let Fb : Fin N → Fin N → FockSpace V N := fun a b ↦
      gutzwillerProj (bondSingletCreate j k a b
        (bondSingletAnnihilate i j a b (fockBasis c.toModeSet)))
    obtain ⟨r₁, r₂, hr⟩ := hsum_span (Finset.univ : Finset (Fin N))
      (fun a ↦ ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b), Fb a b)
      (fun a _ ↦ hsum_span (Finset.univ.filter (fun b : Fin N ↦ a < b)) (Fb a)
        (fun b _ ↦ hpair a b))
    refine ⟨(-K) * r₁, (-K) * r₂, ?_⟩
    rw [singletHoppingOp_def, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      gutzwillerProj_fockBasis, ite_eq_left c.isSingleHoleConfig_toModeSet.1, LinearMap.sum_apply,
      map_sum]
    simp_rw [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    change (-K) • ∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b), Fb a b = _
    rw [hr, smul_add, smul_smul, smul_smul]

end TJSymmetryAndBasis

end Papers.arxiv_2307_09500
