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

public import Papers.arxiv_2307_09500.TJModel.Operators

/-!
# Three-Site Singlet Hopping, `SU(N)` `t`-`J` Hamiltonian, and Subgraph Casimir Bound

This module completes the operator theory of the `SU(N)` `t`-`J` model (Section IV, Eqs. (16)–(18))
and proves the subgraph Casimir eigenvalue lower bound (Appendix C, Eq. (19)):

1. **Bond singlet operators and three-site singlet hopping `K_{ijk}`**: defines
   `bondSingletAnnihilate` (`Δ_{ij}^{ab}`), `bondSingletCreate` (`Δ_{ij}^{ab †}`), and the
   Gutzwiller-projected three-site singlet hopping `singletHoppingOp` (`K_{ijk}`), and derives its
   exact negative off-diagonal matrix element `-K_{ijk}/2 < 0` on signed permutation states
   (Eq. (18)).
2. **Full `SU(N)` `t`-`J` Hamiltonian**: defines `TJParams`, `totalHeisenbergOp`,
   `totalSingletHoppingOp`, and `tjOp` (Eq. (16)), proving self-adjointness (`fockInner_tjOp_symm`)
   and invariance of `SingleHoleSubspace` (`tjOp_mem_singleHoleSubspace`).
3. **Appendix C subgraph Casimir lower bound**: proves that on any `(N + 1)`-site subgraph block
   `B` (`B.card = N + 1`, `1 ≤ N`) with `N` or `N + 1` fermions, the Casimir difference
   `(∑_{i ∈ B} λ_i)^2 - ∑_{i ∈ B} λ_i^2` is bounded below by `-(N^2 - 1) / 2` (Eq. (19)), with
   equality on `SU(N)` flavor-singlets, yielding the uniform Heisenberg lower bound
   `-(N^2 - 1) J_s / 4`.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Eqs. (16)–(18)) and Appendix  (Eq. (19)).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_09500

/-! ### 1. Bond singlet operators and three-site singlet hopping `K_{ijk}` (Eqs. (16), (18)) -/

section SingletHopping

variable {V : Type*} {N : ℕ}

/-- Bond singlet annihilation operator
`Δ_{ij}^{ab} = (1 / √2)(c_{i,a} c_{j,b} - c_{i,b} c_{j,a})` on `FockSpace V N` (Eq. (16)). -/
@[expose] noncomputable def bondSingletAnnihilate (i j : V) (a b : Fin N) :
    Module.End ℝ (FockSpace V N) :=
  (1 / Real.sqrt 2 : ℝ) •
    (annihilateOp i a ∘ₗ annihilateOp j b - annihilateOp i b ∘ₗ annihilateOp j a)

/-- Definitional expansion of `bondSingletAnnihilate`. -/
theorem bondSingletAnnihilate_def (i j : V) (a b : Fin N) :
    bondSingletAnnihilate (V := V) i j a b =
      (1 / Real.sqrt 2 : ℝ) •
        (annihilateOp i a ∘ₗ annihilateOp j b - annihilateOp i b ∘ₗ annihilateOp j a) := rfl

/-- Bond singlet creation operator
`Δ_{ij}^{ab †} = (1 / √2)(c†_{j,b} c†_{i,a} - c†_{j,a} c†_{i,b})`, adjoint to
`bondSingletAnnihilate i j a b` under `fockInner`. -/
@[expose] noncomputable def bondSingletCreate [DecidableEq V] (i j : V) (a b : Fin N) :
    Module.End ℝ (FockSpace V N) :=
  (1 / Real.sqrt 2 : ℝ) •
    (createOp j b ∘ₗ createOp i a - createOp j a ∘ₗ createOp i b)

/-- Definitional expansion of `bondSingletCreate`. -/
theorem bondSingletCreate_def [DecidableEq V] (i j : V) (a b : Fin N) :
    bondSingletCreate (V := V) i j a b =
      (1 / Real.sqrt 2 : ℝ) •
        (createOp j b ∘ₗ createOp i a - createOp j a ∘ₗ createOp i b) := rfl

/-- `bondSingletCreate i j a b` and `bondSingletAnnihilate i j a b` are mutual adjoints under
`fockInner`. -/
theorem fockInner_bondSingletCreate [Fintype V] [LinearOrder V] (i j : V) (a b : Fin N)
    (ψ φ : FockSpace V N) :
    fockInner (bondSingletCreate i j a b ψ) φ =
      fockInner ψ (bondSingletAnnihilate i j a b φ) := by
  dsimp only [bondSingletCreate, bondSingletAnnihilate, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.comp_apply]
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (createOp j a (createOp i b ψ)), fockInner_smul_left,
    fockInner_add_left, fockInner_smul_left, fockInner_createOp, fockInner_createOp,
    fockInner_createOp, fockInner_createOp, sub_eq_add_neg,
    ← neg_one_smul ℝ (annihilateOp i b (annihilateOp j a φ)), fockInner_smul_right,
    fockInner_add_right, fockInner_smul_right]

/-- Antisymmetry of `bondSingletAnnihilate` under exchanging flavors `a ↔ b`. -/
theorem bondSingletAnnihilate_swap_flavors (i j : V) (a b : Fin N) :
    bondSingletAnnihilate (V := V) i j b a = - bondSingletAnnihilate i j a b := by
  refine LinearMap.ext fun ψ ↦ ?_
  dsimp only [bondSingletAnnihilate, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.neg_apply]
  rw [← smul_neg, neg_sub]

/-- Antisymmetry of `bondSingletCreate` under exchanging flavors `a ↔ b`. -/
theorem bondSingletCreate_swap_flavors [DecidableEq V] (i j : V) (a b : Fin N) :
    bondSingletCreate (V := V) i j b a = - bondSingletCreate i j a b := by
  refine LinearMap.ext fun ψ ↦ ?_
  dsimp only [bondSingletCreate, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.neg_apply]
  rw [← smul_neg, neg_sub]

/-- Symmetry of `bondSingletAnnihilate` under exchanging distinct sites `i ↔ j`. -/
theorem bondSingletAnnihilate_swap_sites {i j : V} (_hij : i ≠ j) (a b : Fin N) :
    bondSingletAnnihilate (V := V) j i a b = bondSingletAnnihilate i j a b := by
  refine LinearMap.ext fun ψ ↦ ?_
  dsimp only [bondSingletAnnihilate, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply]
  have h1 := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm j i a b) ψ
  have h2 := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm j i b a) ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
  rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  congr 1; abel

/-- Symmetry of `bondSingletCreate` under exchanging distinct sites `i ↔ j`. -/
theorem bondSingletCreate_swap_sites [DecidableEq V] {i j : V} (_hij : i ≠ j) (a b : Fin N) :
    bondSingletCreate (V := V) j i a b = bondSingletCreate i j a b := by
  refine LinearMap.ext fun ψ ↦ ?_
  dsimp only [bondSingletCreate, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply]
  have h1 := LinearMap.congr_fun (createOp_comp_createOp_anticomm i j b a) ψ
  have h2 := LinearMap.congr_fun (createOp_comp_createOp_anticomm i j a b) ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h1 h2
  rw [eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2]
  congr 1; abel

/-- Gutzwiller-projected three-site singlet-hopping operator
`K_{ijk} = -K_{ijk} P_G (∑_{a < b} Δ_{jk}^{ab †} Δ_{ij}^{ab}) P_G` (Section IV, Eq. (16)). -/
@[expose] noncomputable def singletHoppingOp [Fintype V] [LinearOrder V] (K : ℝ) (i j k : V) :
    Module.End ℝ (FockSpace V N) :=
  (-K) • (gutzwillerProj ∘ₗ
    (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b),
      bondSingletCreate j k a b ∘ₗ bondSingletAnnihilate i j a b) ∘ₗ
    gutzwillerProj)

/-- Definitional expansion of `singletHoppingOp`. -/
theorem singletHoppingOp_def [Fintype V] [LinearOrder V] (K : ℝ) (i j k : V) :
    singletHoppingOp (V := V) (N := N) K i j k =
      (-K) • (gutzwillerProj ∘ₗ
        (∑ a : Fin N, ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ a < b),
          bondSingletCreate j k a b ∘ₗ bondSingletAnnihilate i j a b) ∘ₗ
        gutzwillerProj) := rfl

private lemma fockInner_gutzwillerProj [Fintype V] [LinearOrder V] (ψ φ : FockSpace V N) :
    fockInner (gutzwillerProj ψ) φ = fockInner ψ (gutzwillerProj φ) := by
  classical
  refine fockInner_linearMap_eq_of_basis _ _ (fun S T ↦ ?_) ψ φ
  rw [gutzwillerProj_fockBasis, gutzwillerProj_fockBasis]
  by_cases hS : IsSingleOccupancy S <;> by_cases hT : IsSingleOccupancy T
  · rw [ite_eq_left hS, ite_eq_left hT]
  · rw [ite_eq_left hS, ite_eq_right hT, fockInner_zero_right, fockInner_fockBasis,
      ite_eq_right (fun h : S = T ↦ hT (by subst h; exact hS))]
  · rw [ite_eq_right hS, ite_eq_left hT, fockInner_zero_left, fockInner_fockBasis,
      ite_eq_right (fun h : S = T ↦ hS (by subst h; exact hT))]
  · rw [ite_eq_right hS, ite_eq_right hT, fockInner_zero_left, fockInner_zero_right]

/-- Adjointness of `singletHoppingOp K i j k` under `fockInner` for distinct adjacent pairs
`i ≠ j` and `j ≠ k`: `(K_{ijk})† = K_{kji}`. -/
theorem fockInner_singletHoppingOp [Fintype V] [LinearOrder V] (K : ℝ) {i j k : V}
    (hij : i ≠ j) (hjk : j ≠ k) (ψ φ : FockSpace V N) :
    fockInner (singletHoppingOp K i j k ψ) φ =
      fockInner ψ (singletHoppingOp K k j i φ) := by
  dsimp only [singletHoppingOp, LinearMap.smul_apply, LinearMap.comp_apply]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  rw [fockInner_smul_left, fockInner_smul_right, fockInner_gutzwillerProj,
    ← fockInner_gutzwillerProj ψ, fockInner_sum_left, fockInner_sum_right]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fockInner_sum_left, fockInner_sum_right]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  calc fockInner (bondSingletCreate j k a b (bondSingletAnnihilate i j a b (gutzwillerProj ψ)))
        (gutzwillerProj φ)
      = fockInner (bondSingletAnnihilate i j a b (gutzwillerProj ψ))
          (bondSingletAnnihilate j k a b (gutzwillerProj φ)) :=
        fockInner_bondSingletCreate j k a b _ _
    _ = fockInner (bondSingletAnnihilate j i a b (gutzwillerProj ψ))
          (bondSingletAnnihilate k j a b (gutzwillerProj φ)) := by
        rw [bondSingletAnnihilate_swap_sites hij, bondSingletAnnihilate_swap_sites hjk]
    _ = fockInner (bondSingletCreate j i a b (bondSingletAnnihilate k j a b (gutzwillerProj φ)))
          (gutzwillerProj ψ) := by
        rw [fockInner_symm, ← fockInner_bondSingletCreate j i a b _ _]
    _ = fockInner (gutzwillerProj ψ)
          (bondSingletCreate j i a b (bondSingletAnnihilate k j a b (gutzwillerProj φ))) :=
        fockInner_symm _ _

private lemma ofLex_modeIdx_fst (i : V) (a : Fin N) : (ofLex (modeIdx i a)).1 = i := rfl

private lemma ofLex_modeIdx_snd (i : V) (a : Fin N) : (ofLex (modeIdx i a)).2 = a := rfl

private lemma modeIdx_injective (i j : V) (a b : Fin N) :
    modeIdx i a = modeIdx j b → i = j ∧ a = b := fun h ↦
  ⟨(ofLex_modeIdx_fst i a).symm.trans ((congr_arg (fun p ↦ (ofLex p).1) h).trans
    (ofLex_modeIdx_fst j b)),
   (ofLex_modeIdx_snd i a).symm.trans ((congr_arg (fun p ↦ (ofLex p).2) h).trans
    (ofLex_modeIdx_snd j b))⟩

private lemma create_annihilate_signedPermState_of_hole [Fintype V] [LinearOrder V] {M : ℕ}
    (e : Fin (M + 1) ≃o V) (flavor : Fin M → Fin N) (τ : Equiv.Perm (Fin (M + 1)))
    {i₀ k₀ : Fin (M + 1)} (hik : i₀ ≠ k₀) (hk : τ k₀ = 0)
    {ma : Fin M} (hi : τ i₀ = ma.succ) :
    createOp (e k₀) (flavor ma) (annihilateOp (e i₀) (flavor ma) (signedPermState e flavor τ)) =
      signedPermState e flavor (τ * Equiv.swap i₀ k₀) := by
  classical
  set c := permSingleHoleState e flavor τ
  have hsingle_τ : IsSingleOccupancy c.toModeSet := c.isSingleHoleConfig_toModeSet.1
  have hhop := projHoppingOp_signedPermState_of_hole (fun _ _ ↦ (1 : ℝ)) e flavor τ hik hk
  rw [projHoppingOp_def, LinearMap.comp_apply, LinearMap.comp_apply, hoppingOp_def,
    LinearMap.smul_apply, LinearMap.sum_apply] at hhop
  have hgut_τ : gutzwillerProj (signedPermState e flavor τ) = signedPermState e flavor τ := by
    rw [signedPermState_def, map_smul, gutzwillerProj_fockBasis, ite_eq_left hsingle_τ]
  rw [hgut_τ] at hhop
  have hvanish_k : ∀ d : Fin N,
      annihilateOp (e k₀) d (signedPermState e flavor τ) = 0 := fun d ↦ by
    rw [signedPermState_def, map_smul, annihilateOp_fockBasis, ite_eq_right, smul_zero]
    intro hm
    simp only [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd,
      permSingleHoleState_occ_apply, hk] at hm
    cases hm
  have hvanish_i : ∀ d : Fin N, d ≠ flavor ma →
      annihilateOp (e i₀) d (signedPermState e flavor τ) = 0 := fun d hd ↦ by
    rw [signedPermState_def, map_smul, annihilateOp_fockBasis, ite_eq_right, smul_zero]
    intro hm
    simp only [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd,
      permSingleHoleState_occ_apply, hi] at hm
    exact hd (Option.some.inj hm).symm
  have hsum : (∑ d : Fin N,
      (createOp (e i₀) d ∘ₗ annihilateOp (e k₀) d +
       createOp (e k₀) d ∘ₗ annihilateOp (e i₀) d) (signedPermState e flavor τ)) =
      createOp (e k₀) (flavor ma)
        (annihilateOp (e i₀) (flavor ma) (signedPermState e flavor τ)) := by
    rw [Finset.sum_eq_single (flavor ma)]
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, hvanish_k, map_zero, zero_add]
    · intro d _ hd
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hvanish_k, hvanish_i d hd,
        map_zero, add_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum, map_smul] at hhop
  have hgut_lhs : gutzwillerProj (createOp (e k₀) (flavor ma)
      (annihilateOp (e i₀) (flavor ma) (signedPermState e flavor τ))) =
      createOp (e k₀) (flavor ma)
        (annihilateOp (e i₀) (flavor ma) (signedPermState e flavor τ)) := by
    have hm_i : modeIdx (e i₀) (flavor ma) ∈ c.toModeSet := by
      simp [c, SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd, hi]
    have hnot_k : modeIdx (e k₀) (flavor ma) ∉ c.toModeSet.erase (modeIdx (e i₀) (flavor ma)) := by
      intro hm; have hmem := Finset.mem_of_mem_erase hm
      simp only [c, SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd,
        permSingleHoleState_occ_apply, hk] at hmem
      cases hmem
    have hsingle_new : IsSingleOccupancy
        (insert (modeIdx (e k₀) (flavor ma))
          (c.toModeSet.erase (modeIdx (e i₀) (flavor ma)))) := by
      intro u
      by_cases huk : u = e k₀
      · subst huk
        have hf : (insert (modeIdx (e k₀) (flavor ma))
            (c.toModeSet.erase (modeIdx (e i₀) (flavor ma)))).filter
            (fun p ↦ (ofLex p).1 = e k₀) = {modeIdx (e k₀) (flavor ma)} := by
          ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
            Finset.mem_singleton]
          refine ⟨?_, fun hp ↦ ⟨Or.inl hp, by simp [hp, ofLex_modeIdx_fst]⟩⟩
          rintro ⟨rfl | ⟨_, hpS⟩, hpk⟩
          · rfl
          · exfalso
            simp only [c, SingleHoleState.mem_toModeSet, hpk,
              permSingleHoleState_occ_apply, hk] at hpS
            cases hpS
        rw [hf]; exact le_of_eq (Finset.card_singleton _)
      · have hf : (insert (modeIdx (e k₀) (flavor ma))
            (c.toModeSet.erase (modeIdx (e i₀) (flavor ma)))).filter
            (fun p ↦ (ofLex p).1 = u) ⊆
            c.toModeSet.filter (fun p ↦ (ofLex p).1 = u) := by
          intro p hp; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hp ⊢
          rcases hp.1 with rfl | ⟨_, hpS⟩
          · exact absurd (by simpa [ofLex_modeIdx_fst] using hp.2.symm) huk
          · exact ⟨hpS, hp.2⟩
        exact le_trans (Finset.card_le_card hf) (hsingle_τ u)
    rw [signedPermState_def, map_smul, annihilateOp_fockBasis, ite_eq_left hm_i, map_smul,
      map_smul, map_smul, createOp_fockBasis, ite_eq_right hnot_k, map_smul, map_smul,
      gutzwillerProj_fockBasis, ite_eq_left hsingle_new]
  rw [hgut_lhs] at hhop
  have h1 := congr_arg ((-1 : ℝ) • ·) hhop
  simpa [smul_smul] using h1

/-- **Three-site singlet hopping action on signed permutation states (Eq. (18))**:
when `i₀, j₀, k₀` are pairwise distinct, `τ k₀ = 0` (hole at `e k₀`), `τ i₀ = ma.succ`,
`τ j₀ = mb.succ`, and `flavor ma ≠ flavor mb`, applying `singletHoppingOp K (e i₀) (e j₀) (e k₀)`
to `|τ⟩` produces
`(-K / 2) • |τ * swap i₀ k₀⟩ + (-K / 2) • |τ * swap j₀ k₀ * swap i₀ j₀⟩`. -/
theorem singletHoppingOp_signedPermState [Fintype V] [LinearOrder V] {M : ℕ}
    (e : Fin (M + 1) ≃o V) (flavor : Fin M → Fin N) (K : ℝ)
    {i₀ j₀ k₀ : Fin (M + 1)} (hij : i₀ ≠ j₀) (hjk : j₀ ≠ k₀) (hik : i₀ ≠ k₀)
    (τ : Equiv.Perm (Fin (M + 1))) (hk : τ k₀ = 0)
    {ma mb : Fin M} (hi : τ i₀ = ma.succ) (hj : τ j₀ = mb.succ)
    (hab : flavor ma ≠ flavor mb) :
    singletHoppingOp K (e i₀) (e j₀) (e k₀) (signedPermState e flavor τ) =
      (-K / 2) • signedPermState e flavor (τ * Equiv.swap i₀ k₀) +
        (-K / 2) • signedPermState e flavor (τ * Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀) := by
  classical
  set a := flavor ma
  set b := flavor mb
  set ψ := signedPermState e flavor τ
  have heij : e i₀ ≠ e j₀ := fun h ↦ hij (e.injective h)
  have hejk : e j₀ ≠ e k₀ := fun h ↦ hjk (e.injective h)
  have heik : e i₀ ≠ e k₀ := fun h ↦ hik (e.injective h)
  have hgut_ψ : gutzwillerProj ψ = ψ := by
    dsimp only [ψ]
    rw [signedPermState_def, map_smul, gutzwillerProj_fockBasis,
      ite_eq_left (permSingleHoleState e flavor τ).isSingleHoleConfig_toModeSet.1]
  have hann_j : ∀ c : Fin N, c ≠ b → annihilateOp (e j₀) c ψ = 0 := fun c hc ↦ by
    dsimp only [ψ]
    rw [signedPermState_def, map_smul, annihilateOp_fockBasis, ite_eq_right, smul_zero]
    intro hm
    simp only [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd,
      permSingleHoleState_occ_apply, hj] at hm
    exact hc (Option.some.inj hm).symm
  have hann_i : ∀ c : Fin N, c ≠ a → annihilateOp (e i₀) c ψ = 0 := fun c hc ↦ by
    dsimp only [ψ]
    rw [signedPermState_def, map_smul, annihilateOp_fockBasis, ite_eq_right, smul_zero]
    intro hm
    simp only [SingleHoleState.mem_toModeSet, ofLex_modeIdx_fst, ofLex_modeIdx_snd,
      permSingleHoleState_occ_apply, hi] at hm
    exact hc (Option.some.inj hm).symm
  have hann_ij : ∀ a' b' : Fin N, a' ≠ a → annihilateOp (e i₀) a' (annihilateOp (e j₀) b' ψ) = 0 :=
    fun a' b' ha' ↦ by
      have hc := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm (e i₀) (e j₀) a' b') ψ
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hc
      rw [eq_neg_of_add_eq_zero_left hc, hann_i a' ha', map_zero, neg_zero]
  have hpair : bondSingletCreate (e j₀) (e k₀) a b (bondSingletAnnihilate (e i₀) (e j₀) a b ψ) =
      (1 / 2 : ℝ) • (signedPermState e flavor (τ * Equiv.swap i₀ k₀) +
        signedPermState e flavor (τ * Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀)) := by
    dsimp only [bondSingletAnnihilate, bondSingletCreate, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.comp_apply]
    simp only [hann_j a hab, map_zero, sub_zero, map_smul]
    rw [← smul_sub, smul_smul]
    have hsqrt : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
    rw [hsqrt]
    congr 1
    have ht1 : createOp (e k₀) b (createOp (e j₀) a
        (annihilateOp (e i₀) a (annihilateOp (e j₀) b ψ))) =
        signedPermState e flavor (τ * Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀) := by
      have c1 := LinearMap.congr_fun (annihilateOp_comp_createOp_anticomm (e i₀) (e j₀) a a)
        (annihilateOp (e j₀) b ψ)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Prod.mk.injEq,
        heij, false_and, ↓reduceIte] at c1
      have c2 := LinearMap.congr_fun (annihilateOp_comp_createOp_anticomm (e i₀) (e k₀) a b)
        (createOp (e j₀) a (annihilateOp (e j₀) b ψ))
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Prod.mk.injEq,
        heik, false_and, ↓reduceIte] at c2
      have c3 := LinearMap.congr_fun (createOp_comp_createOp_anticomm (e k₀) (e j₀) b a)
        (annihilateOp (e j₀) b ψ)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at c3
      have c4 := LinearMap.congr_fun (annihilateOp_comp_createOp_anticomm (e i₀) (e j₀) a a)
        (createOp (e k₀) b (annihilateOp (e j₀) b ψ))
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Prod.mk.injEq,
        heij, false_and, ↓reduceIte] at c4
      rw [eq_neg_of_add_eq_zero_right c1, map_neg, eq_neg_of_add_eq_zero_right c2, neg_neg,
        eq_neg_of_add_eq_zero_left c3, map_neg, eq_neg_of_add_eq_zero_left c4, neg_neg]
      rw [create_annihilate_signedPermState_of_hole e flavor τ hjk hk hj]
      have hk' : (τ * Equiv.swap j₀ k₀) j₀ = 0 := by simp [hk]
      have hi' : (τ * Equiv.swap j₀ k₀) i₀ = ma.succ := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hik]
        exact hi
      exact create_annihilate_signedPermState_of_hole e flavor (τ * Equiv.swap j₀ k₀) hij hk' hi'
    have ht2 : createOp (e k₀) a (createOp (e j₀) b
        (annihilateOp (e i₀) a (annihilateOp (e j₀) b ψ))) =
        - signedPermState e flavor (τ * Equiv.swap i₀ k₀) := by
      have c1 := LinearMap.congr_fun (annihilateOp_comp_createOp_anticomm (e i₀) (e j₀) a b)
        (annihilateOp (e j₀) b ψ)
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, Prod.mk.injEq,
        heij, false_and, ↓reduceIte] at c1
      rw [eq_neg_of_add_eq_zero_right c1, map_neg]
      congr 1
      have hsame : createOp (e j₀) b (annihilateOp (e j₀) b ψ) = ψ := by
        have hsum_j : (∑ c : Fin N, createOp (e j₀) c (annihilateOp (e j₀) c ψ)) =
            siteNumOp (e j₀) ψ := by simp [siteNumOp_apply, numOp_apply]
        have hsingle_j : (∑ c : Fin N, createOp (e j₀) c (annihilateOp (e j₀) c ψ)) =
            createOp (e j₀) b (annihilateOp (e j₀) b ψ) := by
          rw [Finset.sum_eq_single b]
          · intro c _ hcb; rw [hann_j c hcb, map_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [← hsingle_j, hsum_j]
        dsimp only [ψ]
        rw [signedPermState_def, map_smul, siteNumOp_fockBasis]
        have hocc_j : (permSingleHoleState e flavor τ).toModeSet.filter
            (fun p ↦ (ofLex p).1 = e j₀) = {modeIdx (e j₀) b} := by
          ext p; simp only [Finset.mem_filter, SingleHoleState.mem_toModeSet,
            permSingleHoleState_occ, Finset.mem_singleton]
          refine ⟨fun ⟨hp, hpi⟩ ↦ ?_, fun hp ↦ by
            simp [hp, ofLex_modeIdx_fst, ofLex_modeIdx_snd, hj, b]⟩
          have hp1 : Fin.cases none (fun m ↦ some (flavor m)) (τ (e.symm (e j₀))) =
              some (ofLex p).2 := hpi ▸ hp
          rw [OrderIso.symm_apply_apply, hj] at hp1
          exact ofLex_inj.mp (Prod.ext hpi (Option.some.inj hp1).symm)
        rw [hocc_j, Finset.card_singleton, Nat.cast_one, one_smul]
      rw [hsame, create_annihilate_signedPermState_of_hole e flavor τ hik hk hi]
    rw [ht1, ht2, sub_neg_eq_add, add_comm]
  have hsum_eq : (∑ a' : Fin N, ∑ b' ∈ Finset.univ.filter (fun b' : Fin N ↦ a' < b'),
      bondSingletCreate (e j₀) (e k₀) a' b' (bondSingletAnnihilate (e i₀) (e j₀) a' b' ψ)) =
      bondSingletCreate (e j₀) (e k₀) a b (bondSingletAnnihilate (e i₀) (e j₀) a b ψ) := by
    have hvanish_pair : ∀ a' b' : Fin N, ¬ (a' = a ∧ b' = b) → ¬ (a' = b ∧ b' = a) →
        bondSingletAnnihilate (e i₀) (e j₀) a' b' ψ = 0 := by
      intro a' b' h1 h2
      dsimp only [bondSingletAnnihilate, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.comp_apply]
      by_cases hb' : b' = b
      · subst hb'
        by_cases ha'b : a' = b
        · subst ha'b; rw [sub_self, smul_zero]
        · have ha' : a' ≠ a := fun h ↦ h1 ⟨h, rfl⟩
          rw [hann_ij a' b ha', hann_j a' ha'b, map_zero, sub_self, smul_zero]
      · by_cases ha' : a' = b
        · subst ha'
          have hb'' : b' ≠ a := fun h ↦ h2 ⟨rfl, h⟩
          rw [hann_j b' hb', map_zero, zero_sub, hann_ij b' b hb'', neg_zero, smul_zero]
        · rw [hann_j b' hb', hann_j a' ha', map_zero, map_zero, sub_self, smul_zero]
    rcases lt_trichotomy a b with hlt | heq_ab | hgt
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · intro b' _ hbb'
          rw [hvanish_pair a b' (fun h ↦ hbb' h.2) (fun h ↦ hab h.1), map_zero]
        · intro hb; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hb
      · intro a' _ ha'a
        refine Finset.sum_eq_zero fun b' hb' ↦ ?_
        have hlt' : a' < b' := (Finset.mem_filter.mp hb').2
        rw [hvanish_pair a' b' (fun h ↦ ha'a h.1)
          (fun h ↦ by cases h.1; cases h.2; exact not_lt.mpr (le_of_lt hlt) hlt'), map_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · exact absurd heq_ab hab
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · rw [bondSingletAnnihilate_swap_flavors, bondSingletCreate_swap_flavors,
            LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg]
        · intro b' _ hb'a
          rw [hvanish_pair b b' (fun h ↦ hab h.1.symm) (fun h ↦ hb'a h.2), map_zero]
        · intro ha; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) ha
      · intro a' _ ha'b
        refine Finset.sum_eq_zero fun b' hb' ↦ ?_
        have hlt' : a' < b' := (Finset.mem_filter.mp hb').2
        rw [hvanish_pair a' b' (fun h ↦ by
              cases h.1; cases h.2; exact not_lt.mpr (le_of_lt hgt) hlt')
          (fun h ↦ ha'b h.1), map_zero]
      · intro hb; exact absurd (Finset.mem_univ b) hb
  dsimp only [singletHoppingOp, LinearMap.smul_apply, LinearMap.comp_apply]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  rw [hgut_ψ, hsum_eq, hpair, map_smul, map_add]
  have hgut_1 : gutzwillerProj (signedPermState e flavor (τ * Equiv.swap i₀ k₀)) =
      signedPermState e flavor (τ * Equiv.swap i₀ k₀) := by
    rw [signedPermState_def, map_smul, gutzwillerProj_fockBasis, ite_eq_left
      (permSingleHoleState e flavor (τ * Equiv.swap i₀ k₀)).isSingleHoleConfig_toModeSet.1]
  have hgut_2 : gutzwillerProj
      (signedPermState e flavor (τ * Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀)) =
      signedPermState e flavor (τ * Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀) := by
    rw [signedPermState_def, map_smul, gutzwillerProj_fockBasis, ite_eq_left
      (permSingleHoleState e flavor
        (τ * Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀)).isSingleHoleConfig_toModeSet.1]
  rw [hgut_1, hgut_2, smul_smul, smul_add]
  congr 1 <;> congr 1 <;> ring

private lemma fockInner_signedPermState_orth [Fintype V] [LinearOrder V] {M : ℕ}
    (e : Fin (M + 1) ≃o V) {flavor : Fin M → Fin N} (hflav : Function.Injective flavor)
    (σ τ : Equiv.Perm (Fin (M + 1))) :
    fockInner (signedPermState e flavor σ) (signedPermState e flavor τ) =
      if σ = τ then 1 else 0 := by
  rw [signedPermState_def, signedPermState_def, fockInner_smul_left, fockInner_smul_right,
    fockInner_fockBasis]
  by_cases hστ : σ = τ
  · subst hστ; rw [ite_eq_left rfl, ite_eq_left rfl]
    rw [permSignFactor_def]
    set k := (σ.symm 0 : ℕ)
    set u := Equiv.Perm.sign σ
    have hz : (u : ℤ) * (u : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self]; rfl
    have hu : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by exact_mod_cast hz
    calc (((-1 : ℝ) ^ k) * (u : ℝ)) * ((((-1 : ℝ) ^ k) * (u : ℝ)) * 1)
        = (((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k)) * ((u : ℝ) * (u : ℝ)) := by ring
      _ = ((-1 : ℝ) ^ (2 * k)) * 1 := by rw [← pow_add, ← two_mul, hu]
      _ = 1 := by rw [Even.neg_one_pow (even_two_mul k), one_mul]
  · have hset : (permSingleHoleState e flavor σ).toModeSet ≠
        (permSingleHoleState e flavor τ).toModeSet := fun h ↦ by
      have hc := SingleHoleState.toModeSet_injective h
      apply hστ; ext k
      have hk := congr_arg (fun s ↦ s.occ (e k)) hc
      simp only [permSingleHoleState_occ_apply] at hk
      cases h1 : σ k using Fin.cases with
      | zero =>
        rw [h1] at hk
        cases h2 : τ k using Fin.cases with
        | zero => rfl
        | succ m => rw [h2] at hk; simp at hk
      | succ m₁ =>
        rw [h1] at hk
        cases h2 : τ k using Fin.cases with
        | zero => rw [h2] at hk; simp at hk
        | succ m₂ =>
          rw [h2] at hk
          simp only [Fin.cases_succ, Option.some.injEq] at hk
          exact congr_arg (fun m : Fin M ↦ (m.succ : ℕ)) (hflav hk)
    rw [ite_eq_right hστ, ite_eq_right hset, mul_zero, mul_zero]

/-- **Exact off-diagonal matrix element of `singletHoppingOp` (Eq. (18))**: when `i₀, j₀, k₀` are
pairwise distinct, `τ k₀ = 0`, `τ i₀ = ma.succ`, `τ j₀ = mb.succ` with `flavor ma ≠ flavor mb`,
applying `singletHoppingOp K (e i₀) (e j₀) (e k₀)` to `|τ⟩` produces matrix element `-K / 2 < 0`
for `K > 0` at both `σ = τ * swap i₀ k₀` and `σ = τ * swap j₀ k₀ * swap i₀ j₀`, and `0` elsewhere.
-/
theorem fockInner_singletHoppingOp_signedPermState [Fintype V] [LinearOrder V] {M : ℕ}
    (e : Fin (M + 1) ≃o V) {flavor : Fin M → Fin N} (hflav : Function.Injective flavor)
    (K : ℝ) {i₀ j₀ k₀ : Fin (M + 1)} (hij : i₀ ≠ j₀) (hjk : j₀ ≠ k₀) (hik : i₀ ≠ k₀)
    (τ : Equiv.Perm (Fin (M + 1))) (hk : τ k₀ = 0)
    {ma mb : Fin M} (hi : τ i₀ = ma.succ) (hj : τ j₀ = mb.succ)
    (hab : flavor ma ≠ flavor mb) (σ : Equiv.Perm (Fin (M + 1))) :
    fockInner (signedPermState e flavor σ)
      (singletHoppingOp K (e i₀) (e j₀) (e k₀) (signedPermState e flavor τ)) =
      if σ = τ * Equiv.swap i₀ k₀ ∨ σ = τ * Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀ then -K / 2
      else 0 := by
  rw [singletHoppingOp_signedPermState e flavor K hij hjk hik τ hk hi hj hab,
    fockInner_add_right, fockInner_smul_right, fockInner_smul_right,
    fockInner_signedPermState_orth e hflav, fockInner_signedPermState_orth e hflav]
  by_cases h1 : σ = τ * Equiv.swap i₀ k₀
  · have h2 : σ ≠ τ * Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀ := by
      intro h; rw [h1] at h
      have hj_eval := congr_arg (fun π : Equiv.Perm (Fin (M + 1)) ↦ π j₀) h
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij.symm hjk,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij hik] at hj_eval
      rw [hj, hi] at hj_eval
      exact hab (congr_arg flavor (Fin.succ_inj.mp hj_eval.symm))
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]; ring
  · by_cases h2 : σ = τ * Equiv.swap j₀ k₀ * Equiv.swap i₀ j₀
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]; ring

end SingletHopping

/-! ### 2. Full `SU(N)` `t`-`J` Hamiltonian `TJParams` and `tjOp` (Section IV, Eq. (16)) -/

section TJHamiltonian

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- Parameters of the `SU(N)` `t`-`J` model on a simple graph `G` (Section IV, Eq. (16)):
`U = ∞` Hubbard parameters `(t_{ij}, V({n_i}))`, together with symmetric nonnegative Heisenberg
couplings `J_{ij} ≥ 0` on edges of `G` and reversal-symmetric nonnegative three-site singlet
hopping amplitudes `K_{ijk} = K_{kji} ≥ 0` on two-step walks `i - j - k` (`i ≠ k`). -/
@[ext]
structure TJParams (G : SimpleGraph V) extends HubbardParams G where
  /-- Heisenberg exchange coupling `J_{ij} ≥ 0` between adjacent sites `i` and `j`. -/
  J : V → V → ℝ
  /-- Symmetry `J_{ij} = J_{ji}`. -/
  J_symm : ∀ i j, J i j = J j i
  /-- Nonnegativity `J_{ij} ≥ 0` on edges of `G`. -/
  J_nonneg : ∀ {i j}, G.Adj i j → 0 ≤ J i j
  /-- Vanishing of `J_{ij}` on non-adjacent site pairs. -/
  J_zero_of_not_adj : ∀ {i j}, ¬ G.Adj i j → J i j = 0
  /-- Three-site singlet hopping amplitude `K_{ijk} ≥ 0` on walks `i - j - k`. -/
  K : V → V → V → ℝ
  /-- Reversal symmetry `K_{ijk} = K_{kji}` ensuring self-adjointness. -/
  K_symm : ∀ i j k, K i j k = K k j i
  /-- Nonnegativity `K_{ijk} ≥ 0` on distinct-endpoint walks `i - j - k`. -/
  K_nonneg : ∀ {i j k}, G.Adj i j → G.Adj j k → i ≠ k → 0 ≤ K i j k
  /-- Vanishing of `K_{ijk}` outside distinct-endpoint walks `i - j - k`. -/
  K_zero_of_not_walk : ∀ {i j k}, ¬ (G.Adj i j ∧ G.Adj j k ∧ i ≠ k) → K i j k = 0

/-- Total `SU(N)` Heisenberg exchange operator `∑_{⟨i,j⟩} J_{ij}` summed over undirected edges
of `G` (Eq. (16)). -/
@[expose] noncomputable def totalHeisenbergOp (G : SimpleGraph V) (J : V → V → ℝ) :
    Module.End ℝ (FockSpace V N) :=
  ((1 / 2 : ℝ)) • ∑ i : V, ∑ j : V,
    @ite _ (G.Adj i j) (Classical.propDecidable _) (heisenbergBondOp (J i j) i j) 0

/-- Definitional expansion of `totalHeisenbergOp`. -/
theorem totalHeisenbergOp_def (G : SimpleGraph V) (J : V → V → ℝ) :
    (totalHeisenbergOp G J : Module.End ℝ (FockSpace V N)) =
      ((1 / 2 : ℝ)) • ∑ i : V, ∑ j : V,
        @ite _ (G.Adj i j) (Classical.propDecidable _) (heisenbergBondOp (J i j) i j) 0 := rfl

/-- Total three-site singlet-hopping operator `∑_{⟨i,j,k⟩} K_{ijk}` summed over two-step walks
`i - j - k` (`i ≠ k`) of `G` (Eq. (16)). -/
@[expose] noncomputable def totalSingletHoppingOp (G : SimpleGraph V) (K : V → V → V → ℝ) :
    Module.End ℝ (FockSpace V N) :=
  ∑ i : V, ∑ j : V, ∑ k : V,
    @ite _ (G.Adj i j ∧ G.Adj j k ∧ i ≠ k) (Classical.propDecidable _)
      (singletHoppingOp (K i j k) i j k) 0

/-- Definitional expansion of `totalSingletHoppingOp`. -/
theorem totalSingletHoppingOp_def (G : SimpleGraph V) (K : V → V → V → ℝ) :
    (totalSingletHoppingOp G K : Module.End ℝ (FockSpace V N)) =
      ∑ i : V, ∑ j : V, ∑ k : V,
        @ite _ (G.Adj i j ∧ G.Adj j k ∧ i ≠ k) (Classical.propDecidable _)
          (singletHoppingOp (K i j k) i j k) 0 := rfl

/-- Full `SU(N)` `t`-`J` Hamiltonian
`H_{t-J} = H + ∑_{⟨i,j⟩} J_{ij} + ∑_{⟨i,j,k⟩} K_{ijk}` on `FockSpace V N` (Eq. (16)). -/
@[expose] noncomputable def tjOp (G : SimpleGraph V) (params : TJParams G) :
    Module.End ℝ (FockSpace V N) :=
  hubbardOp G params.toHubbardParams +
    totalHeisenbergOp G params.J +
    totalSingletHoppingOp G params.K

/-- Definitional expansion of `tjOp`. -/
theorem tjOp_def (G : SimpleGraph V) (params : TJParams G) :
    (tjOp G params : Module.End ℝ (FockSpace V N)) =
      hubbardOp G params.toHubbardParams +
        totalHeisenbergOp G params.J +
        totalSingletHoppingOp G params.K := rfl

/-- Self-adjointness of `tjOp G params` under `fockInner`. -/
theorem fockInner_tjOp_symm (G : SimpleGraph V) (params : TJParams G) (ψ φ : FockSpace V N) :
    fockInner (tjOp G params ψ) φ = fockInner ψ (tjOp G params φ) := by
  dsimp only [tjOp, LinearMap.add_apply]
  rw [fockInner_add_left, fockInner_add_left, fockInner_add_right, fockInner_add_right,
    fockInner_hubbardOp_symm]
  congr 1
  · congr 1
    dsimp only [totalHeisenbergOp, LinearMap.smul_apply]
    simp only [LinearMap.sum_apply]
    rw [fockInner_smul_left, fockInner_smul_right, fockInner_sum_left, fockInner_sum_right]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fockInner_sum_left, fockInner_sum_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hadj
    · refine fockInner_linearMap_eq_of_basis _ _ (fun S T ↦ ?_) ψ φ
      have hcomm : ∀ U : Finset (V ×ₗ Fin N),
          siteNumOp i (siteNumOp j (siteFlavorSwapOp i j (fockBasis U))) =
            siteFlavorSwapOp i j (siteNumOp i (siteNumOp j (fockBasis U))) := fun U ↦ by
        rw [siteNumOp_fockBasis, map_smul, siteNumOp_fockBasis, smul_smul, map_smul,
          siteFlavorSwapOp_fockBasis]
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          cases hUi : siteFlavorOpt U i with
          | none => simp
          | some a =>
            cases hUj : siteFlavorOpt U j with
            | none => simp
            | some b =>
              dsimp only
              have hS1 : (swapSiteModes i j a b U).filter (fun p ↦ (ofLex p).1 = i) =
                  {modeIdx i b} := by
                rw [swapSiteModes_def]; ext p
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
                  Finset.mem_singleton]
                refine ⟨?_, fun hp ↦ ⟨Or.inl hp, by simp [hp, ofLex_modeIdx_fst]⟩⟩
                rintro ⟨rfl | rfl | ⟨_, _, hpU⟩, hpk⟩
                · rfl
                · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) (Ne.symm hij)
                · have hf := (siteFlavorOpt_eq_some_iff U i a).mp hUi
                  have hm' : p ∈ U.filter (fun q ↦ (ofLex q).1 = i) :=
                    Finset.mem_filter.mpr ⟨hpU, hpk⟩
                  rw [hf, Finset.mem_singleton] at hm'
                  exact absurd hm' (by assumption)
              have hS2 : (swapSiteModes i j a b U).filter (fun p ↦ (ofLex p).1 = j) =
                  {modeIdx j a} := by
                rw [swapSiteModes_def]; ext p
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
                  Finset.mem_singleton]
                refine ⟨?_, fun hp ↦ ⟨Or.inr (Or.inl hp), by simp [hp, ofLex_modeIdx_fst]⟩⟩
                rintro ⟨rfl | rfl | ⟨hpj, _, hpU⟩, hpk⟩
                · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) hij
                · rfl
                · have hf := (siteFlavorOpt_eq_some_iff U j b).mp hUj
                  have hm' : p ∈ U.filter (fun q ↦ (ofLex q).1 = j) :=
                    Finset.mem_filter.mpr ⟨hpU, hpk⟩
                  rw [hf, Finset.mem_singleton] at hm'
                  exact absurd hm' hpj
              have hU1 := (siteFlavorOpt_eq_some_iff U i a).mp hUi
              have hU2 := (siteFlavorOpt_eq_some_iff U j b).mp hUj
              rw [siteNumOp_fockBasis, map_smul, siteNumOp_fockBasis, smul_smul,
                hS1, hS2, hU1, hU2]
              simp only [Finset.card_singleton, Nat.cast_one, mul_one, one_smul]
      have hnum_symm : ∀ x y : FockSpace V N,
          fockInner (siteNumOp i (siteNumOp j x)) y =
            fockInner x (siteNumOp i (siteNumOp j y)) := fun x y ↦
        fockInner_linearMap_eq_of_basis (siteNumOp i ∘ₗ siteNumOp j)
          (siteNumOp i ∘ₗ siteNumOp j) (fun U W ↦ by
            dsimp only [LinearMap.comp_apply]
            rw [siteNumOp_fockBasis, map_smul, siteNumOp_fockBasis, smul_smul,
              siteNumOp_fockBasis, map_smul, siteNumOp_fockBasis, smul_smul,
              fockInner_smul_left, fockInner_smul_right, fockInner_fockBasis]
            split_ifs with hUW
            · subst hUW; ring
            · simp) x y
      simp only [heisenbergBondOp_def, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.id_apply]
      rw [fockInner_smul_left, fockInner_smul_right, sub_eq_add_neg,
        ← neg_one_smul ℝ (siteNumOp i (siteNumOp j (fockBasis S))), fockInner_add_left,
        fockInner_smul_left, fockInner_siteFlavorSwapOp, sub_eq_add_neg,
        ← neg_one_smul ℝ (siteNumOp i (siteNumOp j (fockBasis T))), fockInner_add_right,
        fockInner_smul_right, hnum_symm, hnum_symm, hcomm T]
    · simp
  · dsimp only [totalSingletHoppingOp]
    simp_rw [LinearMap.sum_apply]
    rw [fockInner_sum_left, fockInner_sum_right]
    simp_rw [fockInner_sum_left, fockInner_sum_right]
    conv_lhs =>
      rw [Finset.sum_comm]
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    have hwalk : (G.Adj i j ∧ G.Adj j k ∧ i ≠ k) ↔ (G.Adj k j ∧ G.Adj j i ∧ k ≠ i) :=
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2.symm, h1.symm, h3.symm⟩,
       fun ⟨h1, h2, h3⟩ ↦ ⟨h2.symm, h1.symm, h3.symm⟩⟩
    by_cases hw : G.Adj i j ∧ G.Adj j k ∧ i ≠ k
    · have hw' : G.Adj k j ∧ G.Adj j i ∧ k ≠ i := hwalk.mp hw
      rw [ite_eq_left hw, ite_eq_left hw', params.K_symm i j k]
      exact fockInner_singletHoppingOp (params.K k j i) (G.ne_of_adj hw.1) (G.ne_of_adj hw.2.1) ψ φ
    · have hw' : ¬ (G.Adj k j ∧ G.Adj j i ∧ k ≠ i) := fun h ↦ hw (hwalk.mpr h)
      simp [hw, hw']

private lemma gutzwiller_twoBody_mem_singleHoleSubspace
    (i₁ i₂ j₁ j₂ : V) (a₁ a₂ b₁ b₂ : Fin N) {S : Finset (V ×ₗ Fin N)}
    (hS : IsSingleHoleConfig S) :
    gutzwillerProj (createOp i₁ a₁ (createOp i₂ a₂
      (annihilateOp j₁ b₁ (annihilateOp j₂ b₂ (fockBasis S))))) ∈
      SingleHoleSubspace (V := V) (N := N) := by
  classical
  rw [annihilateOp_fockBasis]
  split_ifs with h1
  · rw [map_smul, annihilateOp_fockBasis]
    split_ifs with h2
    · rw [smul_smul, map_smul, createOp_fockBasis]
      split_ifs with h3
      · simp
      · rw [smul_smul, map_smul, createOp_fockBasis]
        split_ifs with h4
        · simp
        · rw [smul_smul, map_smul, gutzwillerProj_fockBasis]
          split_ifs with hocc
          · refine Submodule.smul_mem _ _ (fockBasis_mem_singleHoleSubspace ⟨hocc, ?_⟩)
            have hc1 : (S.erase (modeIdx j₂ b₂)).card + 1 = S.card :=
              Finset.card_erase_add_one h1
            have hc2 : ((S.erase (modeIdx j₂ b₂)).erase (modeIdx j₁ b₁)).card + 1 =
                (S.erase (modeIdx j₂ b₂)).card := Finset.card_erase_add_one h2
            have hc3 := Finset.card_insert_of_notMem h3
            have hc4 := Finset.card_insert_of_notMem h4
            have hSc := hS.2
            omega
          · simp
    · simp
  · simp

/-- `tjOp G params` maps `SingleHoleSubspace` into `SingleHoleSubspace`. -/
theorem tjOp_mem_singleHoleSubspace (G : SimpleGraph V) (params : TJParams G)
    {ψ : FockSpace V N} (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    tjOp G params ψ ∈ SingleHoleSubspace (V := V) (N := N) := by
  classical
  rw [tjOp, LinearMap.add_apply, LinearMap.add_apply]
  refine Submodule.add_mem _ (Submodule.add_mem _
    (hubbardOp_mem_singleHoleSubspace G params.toHubbardParams hψ) ?_) ?_
  · refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hψ
    rintro _ ⟨S, hS, rfl⟩
    dsimp only [totalHeisenbergOp, LinearMap.smul_apply]
    simp only [LinearMap.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_)
    split_ifs with hadj
    · have hij : i ≠ j := G.ne_of_adj hadj
      rw [heisenbergBondOp_def, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        LinearMap.id_apply]
      refine Submodule.smul_mem _ _ ?_
      have hnum_sub : siteNumOp i (siteNumOp j (fockBasis S)) ∈
          SingleHoleSubspace (V := V) (N := N) := by
        rw [siteNumOp_fockBasis, map_smul, siteNumOp_fockBasis, smul_smul]
        exact Submodule.smul_mem _ _ (fockBasis_mem_singleHoleSubspace hS)
      refine Submodule.sub_mem _ ?_ hnum_sub
      by_cases hocc : siteFlavorOpt S i ≠ none ∧ siteFlavorOpt S j ≠ none
      · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hocc.1
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hocc.2
        have hnum_eq : siteNumOp i (siteNumOp j (fockBasis S)) = fockBasis S := by
          have hj : siteNumOp j (fockBasis S) = fockBasis S := by
            rw [siteNumOp_fockBasis, (siteFlavorOpt_eq_some_iff S j b).mp hb,
              Finset.card_singleton, Nat.cast_one, one_smul]
          have hi : siteNumOp i (fockBasis S) = fockBasis S := by
            rw [siteNumOp_fockBasis, (siteFlavorOpt_eq_some_iff S i a).mp ha,
              Finset.card_singleton, Nat.cast_one, one_smul]
          rw [hj, hi]
        change siteFlavorSwapOp i j (siteNumOp i (siteNumOp j (fockBasis S))) ∈ SingleHoleSubspace
        rw [hnum_eq, siteFlavorSwapOp_fockBasis, ite_eq_right hij, ha, hb]
        refine fockBasis_mem_singleHoleSubspace ⟨?_, ?_⟩
        · intro k
          by_cases hki : k = i
          · subst hki; have hf1 : (swapSiteModes k j a b S).filter (fun p ↦ (ofLex p).1 = k) =
                {modeIdx k b} := by
              rw [swapSiteModes_def]; ext p
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
                Finset.mem_singleton]
              refine ⟨?_, fun hp ↦ ⟨Or.inl hp, by simp [hp, ofLex_modeIdx_fst]⟩⟩
              rintro ⟨rfl | rfl | ⟨_, _, hpS⟩, hpk⟩
              · rfl
              · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) hij.symm
              · have hf := (siteFlavorOpt_eq_some_iff S k a).mp ha
                have hm' : p ∈ S.filter (fun q ↦ (ofLex q).1 = k) :=
                  Finset.mem_filter.mpr ⟨hpS, hpk⟩
                rw [hf, Finset.mem_singleton] at hm'; exact absurd hm' (by assumption)
            rw [hf1]; exact le_of_eq (Finset.card_singleton _)
          · by_cases hkj : k = j
            · subst hkj; have hf1 : (swapSiteModes i k a b S).filter (fun p ↦ (ofLex p).1 = k) =
                  {modeIdx k a} := by
                rw [swapSiteModes_def]; ext p
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase,
                  Finset.mem_singleton]
                refine ⟨?_, fun hp ↦ ⟨Or.inr (Or.inl hp), by simp [hp, ofLex_modeIdx_fst]⟩⟩
                rintro ⟨rfl | rfl | ⟨_, _, hpS⟩, hpk⟩
                · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) hij
                · rfl
                · have hf := (siteFlavorOpt_eq_some_iff S k b).mp hb
                  have hm' : p ∈ S.filter (fun q ↦ (ofLex q).1 = k) :=
                    Finset.mem_filter.mpr ⟨hpS, hpk⟩
                  rw [hf, Finset.mem_singleton] at hm'; exact absurd hm' (by assumption)
              rw [hf1]; exact le_of_eq (Finset.card_singleton _)
            · have hf1 : (swapSiteModes i j a b S).filter (fun p ↦ (ofLex p).1 = k) =
                  S.filter (fun p ↦ (ofLex p).1 = k) := by
                rw [swapSiteModes_def]; ext p
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
                refine ⟨?_, fun ⟨hpS, hpk⟩ ↦ ⟨Or.inr (Or.inr ⟨?_, ?_, hpS⟩), hpk⟩⟩
                · rintro ⟨rfl | rfl | ⟨_, _, hpS⟩, hpk⟩
                  · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) (Ne.symm hki)
                  · exact absurd (by simpa [ofLex_modeIdx_fst] using hpk) (Ne.symm hkj)
                  · exact ⟨hpS, hpk⟩
                · rintro rfl; exact hkj (by simpa [ofLex_modeIdx_fst] using hpk.symm)
                · rintro rfl; exact hki (by simpa [ofLex_modeIdx_fst] using hpk.symm)
              rw [hf1]; exact hS.1 k
        · have hne_ab : modeIdx i b ≠ modeIdx j a :=
            fun h ↦ hij (modeIdx_injective _ _ _ _ h).1
          have hne_ij : modeIdx i a ≠ modeIdx j b :=
            fun h ↦ hij (modeIdx_injective _ _ _ _ h).1
          have hma := mem_of_siteFlavorOpt_eq_some ha
          have hmb := mem_of_siteFlavorOpt_eq_some hb
          have hnot_ib : modeIdx i b ∉ (S.erase (modeIdx j b)).erase (modeIdx i a) := by
            intro hm; have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
            have hf := (siteFlavorOpt_eq_some_iff S i a).mp ha
            have hm' : modeIdx i b ∈ S.filter (fun p ↦ (ofLex p).1 = i) :=
              Finset.mem_filter.mpr ⟨hmem, rfl⟩
            rw [hf, Finset.mem_singleton] at hm'
            exact (Finset.ne_of_mem_erase hm) hm'
          have hnot_ja : modeIdx j a ∉ (S.erase (modeIdx j b)).erase (modeIdx i a) := by
            intro hm; have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)
            have hf := (siteFlavorOpt_eq_some_iff S j b).mp hb
            have hm' : modeIdx j a ∈ S.filter (fun p ↦ (ofLex p).1 = j) :=
              Finset.mem_filter.mpr ⟨hmem, rfl⟩
            rw [hf, Finset.mem_singleton] at hm'
            exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)) hm'
          have hswap_eq : swapSiteModes i j a b S =
              insert (modeIdx i b)
                (insert (modeIdx j a) ((S.erase (modeIdx j b)).erase (modeIdx i a))) := by
            rw [swapSiteModes_def, Finset.erase_right_comm]
          have hc1 : (S.erase (modeIdx j b)).card + 1 = S.card :=
            Finset.card_erase_add_one hmb
          have hc2 : ((S.erase (modeIdx j b)).erase (modeIdx i a)).card + 1 =
              (S.erase (modeIdx j b)).card :=
            Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne_ij, hma⟩)
          rw [hswap_eq, Finset.card_insert_of_notMem (by simp [hne_ab, hnot_ib]),
            Finset.card_insert_of_notMem hnot_ja]
          have hSc := hS.2
          omega
      · have hzero : siteNumOp i (siteNumOp j (fockBasis S)) = 0 := by
          by_cases hsi : siteFlavorOpt S i = none
          · have hno := siteFlavorOpt_eq_none_of_isSingleOccupancy hS.1 hsi
            have hi0 : siteNumOp i (fockBasis S) = 0 := by
              simp only [siteNumOp_apply, numOp_fockBasis]
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              rw [ite_eq_right]; exact fun hm ↦ absurd hm (hno a)
            rw [siteNumOp_fockBasis, map_smul, hi0, smul_zero]
          · have hsj : siteFlavorOpt S j = none := by
              by_contra hsj; exact hocc ⟨hsi, hsj⟩
            have hno := siteFlavorOpt_eq_none_of_isSingleOccupancy hS.1 hsj
            have hj0 : siteNumOp j (fockBasis S) = 0 := by
              simp only [siteNumOp_apply, numOp_fockBasis]
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              rw [ite_eq_right]; exact fun hm ↦ absurd hm (hno a)
            rw [hj0, map_zero]
        change siteFlavorSwapOp i j (siteNumOp i (siteNumOp j (fockBasis S))) ∈ SingleHoleSubspace
        rw [hzero, map_zero]; exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  · refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hψ
    rintro _ ⟨S, hS, rfl⟩
    dsimp only [totalSingletHoppingOp]
    simp only [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.sum_mem _ fun k _ ↦ ?_
    split_ifs with hw
    · dsimp only [singletHoppingOp, LinearMap.smul_apply, LinearMap.comp_apply]
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
      rw [gutzwillerProj_fockBasis, ite_eq_left hS.1, map_sum]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ ↦ ?_)
      rw [map_sum]
      refine Submodule.sum_mem _ fun b _ ↦ ?_
      dsimp only [bondSingletCreate, bondSingletAnnihilate, LinearMap.smul_apply,
        LinearMap.sub_apply, LinearMap.comp_apply]
      simp only [map_smul, map_sub]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.sub_mem _
          (gutzwiller_twoBody_mem_singleHoleSubspace k j i j b a a b hS)
          (gutzwiller_twoBody_mem_singleHoleSubspace k j i j b a b a hS)))
        (Submodule.smul_mem _ _ (Submodule.sub_mem _
          (gutzwiller_twoBody_mem_singleHoleSubspace k j i j a b a b hS)
          (gutzwiller_twoBody_mem_singleHoleSubspace k j i j a b b a hS))))
    · exact Submodule.zero_mem _

/-- The full `SU(N)` `t`-`J` Hamiltonian restricted to `SingleHoleSubspace`. -/
noncomputable def tjSingleHoleOp (G : SimpleGraph V) (params : TJParams G) :
    Module.End ℝ (SingleHoleSubspace (V := V) (N := N)) :=
  (tjOp G params).restrict (fun _ hψ ↦ tjOp_mem_singleHoleSubspace G params hψ)

end TJHamiltonian

/-! ### 3. Appendix C Subgraph Casimir Lower Bound (Appendix C, Eq. (19)) -/

section AppendixCCasimir

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

omit [Fintype V] [LinearOrder V] in
/-- Real part of the total `SU(N)` generator `∑_{i ∈ B} Re(λ_i^{(r)})` on a block `B ⊆ V`. -/
@[expose] noncomputable def blockGenReOp [DecidableEq V] (gen : SUNGenerators N)
    (r : Fin (N ^ 2 - 1)) (B : Finset V) : Module.End ℝ (FockSpace V N) :=
  ∑ i ∈ B, sunGenReOp gen r i

omit [Fintype V] [LinearOrder V] in
/-- Definitional expansion of `blockGenReOp`. -/
theorem blockGenReOp_def [DecidableEq V] (gen : SUNGenerators N) (r : Fin (N ^ 2 - 1))
    (B : Finset V) :
    blockGenReOp (V := V) gen r B = ∑ i ∈ B, sunGenReOp gen r i := rfl

omit [Fintype V] [LinearOrder V] in
/-- Imaginary part of the total `SU(N)` generator `∑_{i ∈ B} Im(λ_i^{(r)})` on a block `B ⊆ V`. -/
@[expose] noncomputable def blockGenImOp [DecidableEq V] (gen : SUNGenerators N)
    (r : Fin (N ^ 2 - 1)) (B : Finset V) : Module.End ℝ (FockSpace V N) :=
  ∑ i ∈ B, sunGenImOp gen r i

omit [Fintype V] [LinearOrder V] in
/-- Definitional expansion of `blockGenImOp`. -/
theorem blockGenImOp_def [DecidableEq V] (gen : SUNGenerators N) (r : Fin (N ^ 2 - 1))
    (B : Finset V) :
    blockGenImOp (V := V) gen r B = ∑ i ∈ B, sunGenImOp gen r i := rfl

omit [Fintype V] [LinearOrder V] in
/-- Total block `SU(N)` Casimir operator `(∑_{i ∈ B} λ_i)^2` on `FockSpace V N`. -/
@[expose] noncomputable def blockCasimirOp [DecidableEq V] (gen : SUNGenerators N) (B : Finset V) :
    Module.End ℝ (FockSpace V N) :=
  ∑ r : Fin (N ^ 2 - 1),
    (blockGenReOp gen r B ∘ₗ blockGenReOp gen r B - blockGenImOp gen r B ∘ₗ blockGenImOp gen r B)

omit [Fintype V] [LinearOrder V] in
/-- Definitional expansion of `blockCasimirOp`. -/
theorem blockCasimirOp_def [DecidableEq V] (gen : SUNGenerators N) (B : Finset V) :
    blockCasimirOp (V := V) gen B = ∑ r : Fin (N ^ 2 - 1),
      (blockGenReOp gen r B ∘ₗ blockGenReOp gen r B -
       blockGenImOp gen r B ∘ₗ blockGenImOp gen r B) := rfl

omit [Fintype V] [LinearOrder V] in
/-- Sum of single-site Casimir operators `∑_{i ∈ B} (λ_i)^2` on `FockSpace V N`. -/
@[expose] noncomputable def blockSingleCasimirSumOp [DecidableEq V] (gen : SUNGenerators N)
    (B : Finset V) : Module.End ℝ (FockSpace V N) :=
  ∑ i ∈ B, heisenbergDotOp gen i i

omit [Fintype V] [LinearOrder V] in
/-- Definitional expansion of `blockSingleCasimirSumOp`. -/
theorem blockSingleCasimirSumOp_def [DecidableEq V] (gen : SUNGenerators N) (B : Finset V) :
    blockSingleCasimirSumOp (V := V) gen B = ∑ i ∈ B, heisenbergDotOp gen i i := rfl

omit [Fintype V] [LinearOrder V] in
/-- Subgraph Casimir difference `(∑_{i ∈ B} λ_i)^2 - ∑_{i ∈ B} (λ_i)^2` (Appendix C, Eq. (19)). -/
@[expose] noncomputable def blockCasimirDiffOp [DecidableEq V] (gen : SUNGenerators N)
    (B : Finset V) : Module.End ℝ (FockSpace V N) :=
  blockCasimirOp gen B - blockSingleCasimirSumOp gen B

omit [Fintype V] [LinearOrder V] in
/-- Definitional expansion of `blockCasimirDiffOp`. -/
theorem blockCasimirDiffOp_def [DecidableEq V] (gen : SUNGenerators N) (B : Finset V) :
    blockCasimirDiffOp (V := V) gen B =
      blockCasimirOp gen B - blockSingleCasimirSumOp gen B := rfl

/-- Uniform Heisenberg exchange sum `∑_{\{i,j\} ⊂ B} J_{ij}` with `J_{ij} = J_s` on a block `B`. -/
@[expose] noncomputable def blockHeisenbergOp (J_s : ℝ) (B : Finset V) :
    Module.End ℝ (FockSpace V N) :=
  ((1 / 2 : ℝ)) • ∑ i ∈ B, ∑ j ∈ B,
    @ite _ (i ≠ j) (Classical.propDecidable _) (heisenbergBondOp J_s i j) 0

/-- Definitional expansion of `blockHeisenbergOp`. -/
theorem blockHeisenbergOp_def (J_s : ℝ) (B : Finset V) :
    (blockHeisenbergOp J_s B : Module.End ℝ (FockSpace V N)) =
      ((1 / 2 : ℝ)) • ∑ i ∈ B, ∑ j ∈ B,
        @ite _ (i ≠ j) (Classical.propDecidable _) (heisenbergBondOp J_s i j) 0 := rfl

/-- Block pair-density operator `((J_s / 2) * ((N - 1) / (2N))) ∑_{i ≠ j ∈ B} n_i n_j`. -/
@[expose] noncomputable def blockDensityPairOp (J_s : ℝ) (B : Finset V) :
    Module.End ℝ (FockSpace V N) :=
  ((1 / 2 : ℝ) * J_s * (((N : ℝ) - 1) / (2 * (N : ℝ)))) • ∑ i ∈ B, ∑ j ∈ B,
    @ite _ (i ≠ j) (Classical.propDecidable _) (siteNumOp i ∘ₗ siteNumOp j) 0

omit [Fintype V] in
/-- Definitional expansion of `blockDensityPairOp`. -/
theorem blockDensityPairOp_def (J_s : ℝ) (B : Finset V) :
    (blockDensityPairOp J_s B : Module.End ℝ (FockSpace V N)) =
      ((1 / 2 : ℝ) * J_s * (((N : ℝ) - 1) / (2 * (N : ℝ)))) • ∑ i ∈ B, ∑ j ∈ B,
        @ite _ (i ≠ j) (Classical.propDecidable _) (siteNumOp i ∘ₗ siteNumOp j) 0 := rfl

/-- Exact block Casimir identity on single-occupancy configurations:
`∑_{\{i,j\} ⊂ B} J_{ij} = (J_s / 2) ((∑_{i ∈ B} λ_i)^2 - ∑_{i ∈ B} λ_i^2) - density_pair`. -/
theorem blockHeisenbergOp_eq_casimir (gen : SUNGenerators N) (J_s : ℝ) (B : Finset V)
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleOccupancy S) :
    blockHeisenbergOp J_s B (fockBasis S) =
      ((1 / 2 : ℝ) * J_s) • blockCasimirDiffOp gen B (fockBasis S) -
        blockDensityPairOp J_s B (fockBasis S) := by
  have hdiff : blockCasimirDiffOp gen B (fockBasis S) =
      ∑ i ∈ B, ∑ j ∈ B,
        @ite _ (i ≠ j) (Classical.propDecidable _) (heisenbergDotOp gen i j (fockBasis S)) 0 := by
    dsimp only [blockCasimirDiffOp, blockCasimirOp, blockSingleCasimirSumOp, blockGenReOp,
      blockGenImOp, LinearMap.sub_apply]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, heisenbergDotOp_def,
      LinearMap.sub_apply]
    have hre_sum :
        (∑ r : Fin (N ^ 2 - 1),
          ((∑ i ∈ B, ∑ j ∈ B, sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S))) -
           (∑ i ∈ B, ∑ j ∈ B, sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S))))) =
        ∑ i ∈ B, ∑ j ∈ B, ∑ r : Fin (N ^ 2 - 1),
          (sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S)) -
           sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S))) := by
      have h1 : ∀ r : Fin (N ^ 2 - 1),
          (∑ i ∈ B, ∑ j ∈ B, sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S))) -
          (∑ i ∈ B, ∑ j ∈ B, sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S))) =
          ∑ i ∈ B, ∑ j ∈ B,
            (sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S)) -
             sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S))) := fun r ↦ by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_sub_distrib]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have hsplit : ∀ i ∈ B,
        (∑ j ∈ B, ∑ r : Fin (N ^ 2 - 1),
          (sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S)) -
           sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S)))) =
        (∑ r : Fin (N ^ 2 - 1),
          (sunGenReOp gen r i (sunGenReOp gen r i (fockBasis S)) -
           sunGenImOp gen r i (sunGenImOp gen r i (fockBasis S)))) +
        (∑ j ∈ B, @ite _ (i ≠ j) (Classical.propDecidable _)
          (∑ r : Fin (N ^ 2 - 1),
            (sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S)) -
             sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S)))) 0) := by
      intro i hi
      rw [← Finset.add_sum_erase B _ hi]
      congr 1
      have h1 : (∑ j ∈ B.erase i, ∑ r : Fin (N ^ 2 - 1),
          (sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S)) -
           sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S)))) =
          ∑ j ∈ B.erase i, @ite _ (i ≠ j) (Classical.propDecidable _)
            (∑ r : Fin (N ^ 2 - 1),
              (sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S)) -
               sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S)))) 0 :=
        Finset.sum_congr rfl fun j hj ↦ (ite_eq_left (Finset.mem_erase.mp hj).1.symm).symm
      rw [h1]
      symm
      rw [← Finset.add_sum_erase B _ hi, ite_eq_right (not_not.mpr rfl), zero_add]
    have hinner_comm : ∀ r : Fin (N ^ 2 - 1),
        (∑ i ∈ B, sunGenReOp gen r i (∑ j ∈ B, sunGenReOp gen r j (fockBasis S))) =
        ∑ i ∈ B, ∑ j ∈ B, sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S)) := fun r ↦
      Finset.sum_congr rfl fun i _ ↦ map_sum _ _ _
    have hinner_comm_im : ∀ r : Fin (N ^ 2 - 1),
        (∑ i ∈ B, sunGenImOp gen r i (∑ j ∈ B, sunGenImOp gen r j (fockBasis S))) =
        ∑ i ∈ B, ∑ j ∈ B, sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S)) := fun r ↦
      Finset.sum_congr rfl fun i _ ↦ map_sum _ _ _
    simp_rw [map_sum]
    rw [hre_sum, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hdiag : (∑ i ∈ B, ∑ r : Fin (N ^ 2 - 1),
        (sunGenReOp gen r i (sunGenReOp gen r i (fockBasis S)) -
         sunGenImOp gen r i (sunGenImOp gen r i (fockBasis S)))) =
        ∑ i ∈ B, (∑ x : Fin (N ^ 2 - 1), sunGenReOp gen x i (sunGenReOp gen x i (fockBasis S)) -
          ∑ x : Fin (N ^ 2 - 1), sunGenImOp gen x i (sunGenImOp gen x i (fockBasis S))) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_sub_distrib _ _
    have hoff : (∑ i ∈ B, ∑ j ∈ B, @ite _ (i ≠ j) (Classical.propDecidable _)
        (∑ r : Fin (N ^ 2 - 1),
          (sunGenReOp gen r i (sunGenReOp gen r j (fockBasis S)) -
           sunGenImOp gen r i (sunGenImOp gen r j (fockBasis S)))) 0) =
        ∑ i ∈ B, ∑ j ∈ B, @ite _ (i ≠ j) (Classical.propDecidable _)
          (∑ x : Fin (N ^ 2 - 1), sunGenReOp gen x i (sunGenReOp gen x j (fockBasis S)) -
            ∑ x : Fin (N ^ 2 - 1), sunGenImOp gen x i (sunGenImOp gen x j (fockBasis S))) 0 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        split_ifs <;> simp [Finset.sum_sub_distrib]
    rw [hdiag, hoff, add_sub_cancel_left]
  dsimp only [blockHeisenbergOp, blockDensityPairOp, LinearMap.smul_apply]
  simp_rw [LinearMap.sum_apply]
  rw [hdiff, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · rw [← heisenbergBondOp_eq_sun_generators gen J_s hij hS]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_sub,
      smul_smul, mul_assoc]
  · simp

/-- `blockGenReOp gen r B` is self-adjoint and `blockGenImOp gen r B` is skew-adjoint under
`fockInner`, so `fockInner ψ (blockCasimirOp gen B ψ)` is a sum of non-negative norms. -/
theorem fockInner_blockCasimirOp_eq_sum_norms (gen : SUNGenerators N) (B : Finset V)
    (ψ : FockSpace V N) :
    fockInner ψ (blockCasimirOp gen B ψ) =
      ∑ r : Fin (N ^ 2 - 1),
        (fockInner (blockGenReOp gen r B ψ) (blockGenReOp gen r B ψ) +
         fockInner (blockGenImOp gen r B ψ) (blockGenImOp gen r B ψ)) := by
  dsimp only [blockCasimirOp]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [fockInner_sum_right]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (blockGenImOp gen r B (blockGenImOp gen r B ψ)),
    fockInner_add_right, fockInner_smul_right]
  have hre : ∀ x y : FockSpace V N,
      fockInner (blockGenReOp gen r B x) y = fockInner x (blockGenReOp gen r B y) := fun x y ↦ by
    dsimp only [blockGenReOp]
    simp only [LinearMap.sum_apply]
    simp_rw [sunGenReOp_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [fockInner_sum_left, fockInner_sum_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fockInner_sum_left, fockInner_sum_right]
    simp_rw [fockInner_sum_left, fockInner_sum_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hherm : (gen.mat r a b).re = (gen.mat r b a).re := by
      have h := congr_arg Complex.re (congr_fun (congr_fun (gen.isHermitian r).eq b) a)
      simpa using h
    rw [fockInner_smul_left, fockInner_smul_right, fockInner_createOp,
      fockInner_symm (annihilateOp i b x), ← fockInner_createOp i b (annihilateOp i a y) x,
      fockInner_symm _ x, hherm]
  have him : ∀ x y : FockSpace V N,
      fockInner (blockGenImOp gen r B x) y = - fockInner x (blockGenImOp gen r B y) := fun x y ↦ by
    dsimp only [blockGenImOp]
    simp only [LinearMap.sum_apply]
    simp_rw [sunGenImOp_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [fockInner_sum_left, fockInner_sum_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fockInner_sum_left, fockInner_sum_right]
    simp_rw [fockInner_sum_left, fockInner_sum_right]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hskew : (gen.mat r a b).im = -(gen.mat r b a).im := by
      have h := congr_arg Complex.im (congr_fun (congr_fun (gen.isHermitian r).eq b) a)
      exact neg_eq_iff_eq_neg.mp (by simpa using h)
    rw [fockInner_smul_left, fockInner_smul_right, fockInner_createOp,
      fockInner_symm (annihilateOp i b x), ← fockInner_createOp i b (annihilateOp i a y) x,
      fockInner_symm _ x, hskew]
    ring
  rw [← hre, him]; ring

/-- Non-negativity of the total block Casimir `(∑_{i ∈ B} λ_i)^2` on any Fock state, vanishing
if and only if `ψ` is an `SU(N)` flavor-singlet on `B`. -/
theorem fockInner_blockCasimirOp_nonneg (gen : SUNGenerators N) (B : Finset V)
    (ψ : FockSpace V N) :
    0 ≤ fockInner ψ (blockCasimirOp gen B ψ) := by
  rw [fockInner_blockCasimirOp_eq_sum_norms]
  exact Finset.sum_nonneg fun r _ ↦
    add_nonneg (fockInner_self_nonneg _) (fockInner_self_nonneg _)

/-- Predicate characterizing an `SU(N)` flavor-singlet on a site subset `B`: annihilated by every
total generator `∑_{i ∈ B} λ_i^{(r)}`. -/
def IsBlockFlavorSinglet (gen : SUNGenerators N) (B : Finset V) (ψ : FockSpace V N) : Prop :=
  ∀ r : Fin (N ^ 2 - 1), blockGenReOp gen r B ψ = 0 ∧ blockGenImOp gen r B ψ = 0

/-- `fockInner ψ (blockCasimirOp gen B ψ) = 0` if and only if `IsBlockFlavorSinglet gen B ψ`. -/
theorem fockInner_blockCasimirOp_eq_zero_iff (gen : SUNGenerators N) (B : Finset V)
    (ψ : FockSpace V N) :
    fockInner ψ (blockCasimirOp gen B ψ) = 0 ↔ IsBlockFlavorSinglet gen B ψ := by
  rw [fockInner_blockCasimirOp_eq_sum_norms,
    Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦
      add_nonneg (fockInner_self_nonneg _) (fockInner_self_nonneg _))]
  refine ⟨fun h r ↦ ?_, fun h r _ ↦ by
    rw [(h r).1, (h r).2, fockInner_zero_left, add_zero]⟩
  have hr := h r (Finset.mem_univ r)
  have h1 : fockInner (blockGenReOp gen r B ψ) (blockGenReOp gen r B ψ) = 0 :=
    le_antisymm (by linarith [fockInner_self_nonneg (blockGenImOp gen r B ψ)])
      (fockInner_self_nonneg _)
  have h2 : fockInner (blockGenImOp gen r B ψ) (blockGenImOp gen r B ψ) = 0 :=
    le_antisymm (by linarith [fockInner_self_nonneg (blockGenReOp gen r B ψ)])
      (fockInner_self_nonneg _)
  exact ⟨(fockInner_self_eq_zero _).mp h1, (fockInner_self_eq_zero _).mp h2⟩

private lemma siteNumOp_fockBasis_of_siteFlavorOpt {S : Finset (V ×ₗ Fin N)}
    (hS : IsSingleOccupancy S) (i : V) :
    siteNumOp i (fockBasis S) = if siteFlavorOpt S i ≠ none then fockBasis S else 0 := by
  cases hSi : siteFlavorOpt S i with
  | none =>
    have hno := siteFlavorOpt_eq_none_of_isSingleOccupancy hS hSi
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, siteNumOp_apply, numOp_fockBasis]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [ite_eq_right]; exact fun hm ↦ absurd hm (hno a)
  | some a₀ =>
    have hm := mem_of_siteFlavorOpt_eq_some hSi
    have hfi := (siteFlavorOpt_eq_some_iff S i a₀).mp hSi
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, siteNumOp_apply]
    rw [Finset.sum_eq_single a₀]
    · simp [hm]
    · intro a _ haa; rw [numOp_fockBasis, ite_eq_right]
      intro hm'; have hf : modeIdx i a ∈ S.filter (fun p ↦ (ofLex p).1 = i) :=
        Finset.mem_filter.mpr ⟨hm', rfl⟩
      rw [hfi, Finset.mem_singleton] at hf; exact haa (modeIdx_injective _ _ _ _ hf).2
    · intro ha; exact absurd (Finset.mem_univ a₀) ha

/-- On-site Casimir eigenvalue `(λ_i)^2 |S⟩ = ((N^2 - 1)/(2N)) n_i |S⟩` on single-occupancy
configurations (Appendix C, line 520). -/
theorem heisenbergDotOp_self_fockBasis (gen : SUNGenerators N) (i : V)
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleOccupancy S) :
    heisenbergDotOp gen i i (fockBasis S) =
      (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))) • siteNumOp i (fockBasis S) := by
  cases N with
  | zero =>
    rw [heisenbergDotOp_def]; simp [siteNumOp_apply]
  | succ n =>
    have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdot : heisenbergDotOp gen i i (fockBasis S) =
        (1 / 2 : ℝ) • (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          createOp i a (annihilateOp i b (createOp i b (annihilateOp i a (fockBasis S))))) -
        (1 / (2 * ((n + 1 : ℕ) : ℝ))) • siteNumOp i (siteNumOp i (fockBasis S)) := by
      have hcomp : ∀ a b c d : Fin (n + 1),
          ∑ r : Fin ((n + 1) ^ 2 - 1),
            ((gen.mat r a b).re * (gen.mat r c d).re -
             (gen.mat r a b).im * (gen.mat r c d).im) =
          (1 / 2 : ℝ) * ((if a = d ∧ b = c then 1 else 0) -
            (1 / ((n + 1 : ℕ) : ℝ)) * (if a = b ∧ c = d then 1 else 0)) := by
        intro a b c d
        have hsum_re : (∑ r : Fin ((n + 1) ^ 2 - 1), gen.mat r a b * gen.mat r c d).re =
            ∑ r : Fin ((n + 1) ^ 2 - 1),
              ((gen.mat r a b).re * (gen.mat r c d).re -
               (gen.mat r a b).im * (gen.mat r c d).im) := by
          simp only [Complex.re_sum, Complex.mul_re]
        have hhalf : ∀ z : ℂ, ((1 / 2 : ℂ) * z).re = (1 / 2 : ℝ) * z.re := fun z ↦ by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
        have hscale : ∀ z : ℂ,
            ((1 / ((n + 1 : ℕ) : ℂ)) * z).re = (1 / ((n + 1 : ℕ) : ℝ)) * z.re := fun z ↦ by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
            Complex.re_ofReal_mul]
        rw [← hsum_re, sunGenerators_completeness gen a b c d, hhalf, Complex.sub_re, hscale]
        have hite1 : ((if a = d ∧ b = c then (1 : ℂ) else 0).re) =
            if a = d ∧ b = c then 1 else 0 := by split_ifs <;> simp
        have hite2 : ((if a = b ∧ c = d then (1 : ℂ) else 0).re) =
            if a = b ∧ c = d then 1 else 0 := by split_ifs <;> simp
        rw [hite1, hite2]
      have hterm_re : ∀ r : Fin ((n + 1) ^ 2 - 1),
          sunGenReOp gen r i (sunGenReOp gen r i (fockBasis S)) =
            ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
              ((gen.mat r a b).re * (gen.mat r c d).re) •
                createOp i a (annihilateOp i b (createOp i c (annihilateOp i d (fockBasis S)))) :=
        fun r ↦ by
          rw [sunGenReOp_def, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply,
            map_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [LinearMap.sum_apply, map_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, map_smul, smul_smul]
      have hterm_im : ∀ r : Fin ((n + 1) ^ 2 - 1),
          sunGenImOp gen r i (sunGenImOp gen r i (fockBasis S)) =
            ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
              ((gen.mat r a b).im * (gen.mat r c d).im) •
                createOp i a (annihilateOp i b (createOp i c (annihilateOp i d (fockBasis S)))) :=
        fun r ↦ by
          rw [sunGenImOp_def, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [LinearMap.sum_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply,
            map_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [LinearMap.sum_apply, map_sum, map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, map_smul, smul_smul]
      have hsub_in : ∀ r : Fin ((n + 1) ^ 2 - 1),
          sunGenReOp gen r i (sunGenReOp gen r i (fockBasis S)) -
            sunGenImOp gen r i (sunGenImOp gen r i (fockBasis S)) =
          ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
            ((gen.mat r a b).re * (gen.mat r c d).re -
             (gen.mat r a b).im * (gen.mat r c d).im) •
              createOp i a (annihilateOp i b (createOp i c (annihilateOp i d (fockBasis S)))) :=
        fun r ↦ by
          rw [hterm_re r, hterm_im r, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [sub_smul]
      have hdot_expand : heisenbergDotOp gen i i (fockBasis S) =
          ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
            ((1 / 2 : ℝ) * ((if a = d ∧ b = c then 1 else 0) -
              (1 / ((n + 1 : ℕ) : ℝ)) * (if a = b ∧ c = d then 1 else 0))) •
            createOp i a (annihilateOp i b (createOp i c (annihilateOp i d (fockBasis S)))) := by
        rw [heisenbergDotOp_def, LinearMap.sum_apply]
        simp_rw [LinearMap.sub_apply, LinearMap.comp_apply]
        rw [Finset.sum_congr rfl fun r _ ↦ hsub_in r]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_smul, hcomp a b c d]
      rw [hdot_expand]
      have hsplit : ∀ a b c d : Fin (n + 1),
          ((1 / 2 : ℝ) * ((if a = d ∧ b = c then 1 else 0) -
            (1 / ((n + 1 : ℕ) : ℝ)) * (if a = b ∧ c = d then 1 else 0))) •
            createOp i a (annihilateOp i b (createOp i c (annihilateOp i d (fockBasis S)))) =
          (1 / 2 : ℝ) • ((if a = d ∧ b = c then (1 : ℝ) else 0) •
            createOp i a (annihilateOp i b (createOp i c (annihilateOp i d (fockBasis S))))) -
          (1 / (2 * ((n + 1 : ℕ) : ℝ))) • ((if a = b ∧ c = d then (1 : ℝ) else 0) •
            createOp i a (annihilateOp i b (createOp i c (annihilateOp i d (fockBasis S))))) := by
        intro a b c d
        rw [mul_sub, sub_smul, ← smul_smul, ← mul_assoc, ← smul_smul,
          show (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) = 1 / (2 * ((n + 1 : ℕ) : ℝ)) by ring]
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.smul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro d _ hda; simp [Ne.symm hda]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · intro c _ hcb; refine Finset.sum_eq_zero fun d _ ↦ ?_; simp [Ne.symm hcb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · congr 1
        simp only [siteNumOp_apply, numOp_apply, map_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_eq_single c]
          · simp
          · intro d _ hdc; simp [Ne.symm hdc]
          · intro hc; exact absurd (Finset.mem_univ c) hc
        · intro b _ hba; refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
          simp [Ne.symm hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hdot, siteNumOp_fockBasis_of_siteFlavorOpt hS i]
    cases hSi : siteFlavorOpt S i with
    | none =>
      have hno := siteFlavorOpt_eq_none_of_isSingleOccupancy hS hSi
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, map_zero, smul_zero, sub_zero]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_)
      simp only [annihilateOp_fockBasis, ite_eq_right (hno a), map_zero]
    | some a₀ =>
      have hfi := (siteFlavorOpt_eq_some_iff S i a₀).mp hSi
      have hm := mem_of_siteFlavorOpt_eq_some hSi
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      have hdouble : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
          createOp i a (annihilateOp i b (createOp i b (annihilateOp i a (fockBasis S))))) =
          ((n + 1 : ℕ) : ℝ) • fockBasis S := by
        rw [Finset.sum_eq_single a₀]
        · have hterm : ∀ b : Fin (n + 1),
              createOp i a₀ (annihilateOp i b (createOp i b (annihilateOp i a₀ (fockBasis S)))) =
              fockBasis S := fun b ↦ by
            simp only [annihilateOp_fockBasis, ite_eq_left hm, map_smul, createOp_fockBasis]
            have hnotb : modeIdx i b ∉ S.erase (modeIdx i a₀) := by
              intro hmem; have hf : modeIdx i b ∈ S.filter (fun p ↦ (ofLex p).1 = i) :=
                Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hmem, rfl⟩
              rw [hfi, Finset.mem_singleton] at hf
              exact (Finset.ne_of_mem_erase hmem) hf
            rw [ite_eq_right hnotb, map_smul, map_smul, annihilateOp_fockBasis,
              ite_eq_left (Finset.mem_insert_self _ _), Finset.erase_insert hnotb, map_smul,
              createOp_fockBasis]
            have hnota : modeIdx i a₀ ∉ S.erase (modeIdx i a₀) := Finset.notMem_erase _ _
            rw [ite_eq_right hnota, Finset.insert_erase hm]
            simp only [smul_smul, ← pow_add]
            have hev : Even ((S.filter (· < modeIdx i a₀)).card +
                ((S.erase (modeIdx i a₀)).filter (· < modeIdx i b)).card +
                ((insert (modeIdx i b) (S.erase (modeIdx i a₀))).filter (· < modeIdx i b)).card +
                ((S.erase (modeIdx i a₀)).filter (· < modeIdx i a₀)).card) := by
              have hc1 : (insert (modeIdx i b) (S.erase (modeIdx i a₀))).filter
                  (· < modeIdx i b) =
                  (S.erase (modeIdx i a₀)).filter (· < modeIdx i b) := by
                ext p; simp only [Finset.mem_filter, Finset.mem_insert]
                exact ⟨fun ⟨hp, hlt⟩ ↦ ⟨hp.resolve_left (fun h ↦ lt_irrefl _ (h ▸ hlt)), hlt⟩,
                  fun ⟨hp, hlt⟩ ↦ ⟨Or.inr hp, hlt⟩⟩
              have hc2 : (S.erase (modeIdx i a₀)).filter (· < modeIdx i a₀) =
                  S.filter (· < modeIdx i a₀) := by
                ext p; simp only [Finset.mem_filter, Finset.mem_erase]
                exact ⟨fun ⟨⟨_, hp⟩, hlt⟩ ↦ ⟨hp, hlt⟩,
                  fun ⟨hp, hlt⟩ ↦ ⟨⟨fun h ↦ lt_irrefl _ (h ▸ hlt), hp⟩, hlt⟩⟩
              rw [hc1, hc2]
              refine ⟨(S.filter (· < modeIdx i a₀)).card +
                ((S.erase (modeIdx i a₀)).filter (· < modeIdx i b)).card, by ring⟩
            rw [add_assoc ((S.filter (· < modeIdx i a₀)).card) _ _ |>.symm,
              add_assoc _ _ ((S.erase (modeIdx i a₀)).filter (· < modeIdx i a₀)).card |>.symm]
            rw [Even.neg_one_pow hev, one_smul]
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            Nat.cast_smul_eq_nsmul]
        · intro a _ haa; refine Finset.sum_eq_zero fun b _ ↦ ?_
          simp only [annihilateOp_fockBasis]
          rw [ite_eq_right, map_zero, map_zero, map_zero]
          intro hm'; have hf : modeIdx i a ∈ S.filter (fun p ↦ (ofLex p).1 = i) :=
            Finset.mem_filter.mpr ⟨hm', rfl⟩
          rw [hfi, Finset.mem_singleton] at hf; exact haa (modeIdx_injective _ _ _ _ hf).2
        · intro ha; exact absurd (Finset.mem_univ a₀) ha
      have hnum : siteNumOp i (fockBasis S) = fockBasis S := by
        rw [siteNumOp_fockBasis_of_siteFlavorOpt hS i, hSi]; simp
      rw [hdouble, hnum, smul_smul, ← sub_smul]
      congr 1; field_simp

/-- **Appendix C Casimir eigenvalue lower bound for `N` fermions in `B` (Eq. (19), line 524)**:
for `1 ≤ N` and any state `ψ` in the span of single-occupancy basis states with `N` occupied
sites in `B`,
`-((N^2 - 1) / 2) ⟨ψ | ψ⟩ ≤ ⟨ψ | ((∑_{i ∈ B} λ_i)^2 - ∑_{i ∈ B} λ_i^2) ψ⟩`,
with equality if and only if `IsBlockFlavorSinglet gen B ψ`. -/
theorem blockCasimirDiffOp_lower_bound_of_card_eq_N (gen : SUNGenerators N) (hN : 1 ≤ N)
    (B : Finset V) {ψ : FockSpace V N}
    (hψ : ψ ∈ Submodule.span ℝ {v : FockSpace V N | ∃ S : Finset (V ×ₗ Fin N),
      IsSingleOccupancy S ∧ (B.filter (fun i ↦ siteFlavorOpt S i ≠ none)).card = N ∧
      v = fockBasis S}) :
    -(((N : ℝ) ^ 2 - 1) / 2) * fockInner ψ ψ ≤
      fockInner ψ (blockCasimirDiffOp gen B ψ) ∧
    (fockInner ψ (blockCasimirDiffOp gen B ψ) = -(((N : ℝ) ^ 2 - 1) / 2) * fockInner ψ ψ ↔
      IsBlockFlavorSinglet gen B ψ) := by
  have hsingle_eig : blockSingleCasimirSumOp gen B ψ =
      (((N : ℝ) ^ 2 - 1) / 2) • ψ := by
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [map_add, smul_add, ha, hb])
      (fun r _ _ ha ↦ by rw [map_smul, ha, smul_comm]) hψ
    rintro _ ⟨S, hS, hcard, rfl⟩
    dsimp only [blockSingleCasimirSumOp]
    rw [LinearMap.sum_apply]
    simp_rw [heisenbergDotOp_self_fockBasis gen _ hS, siteNumOp_fockBasis_of_siteFlavorOpt hS]
    rw [← Finset.smul_sum, ← Finset.sum_filter, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℝ, hcard, smul_smul]
    congr 1; field_simp
  have hdiff : fockInner ψ (blockCasimirDiffOp gen B ψ) =
      fockInner ψ (blockCasimirOp gen B ψ) - (((N : ℝ) ^ 2 - 1) / 2) * fockInner ψ ψ := by
    dsimp only [blockCasimirDiffOp, LinearMap.sub_apply]
    rw [hsingle_eig, sub_eq_add_neg, ← neg_one_smul ℝ ((((N : ℝ) ^ 2 - 1) / 2) • ψ),
      fockInner_add_right, fockInner_smul_right, fockInner_smul_right]
    ring
  rw [hdiff]
  refine ⟨by linarith [fockInner_blockCasimirOp_nonneg gen B ψ], ?_⟩
  rw [← fockInner_blockCasimirOp_eq_zero_iff gen B ψ]
  constructor <;> intro h <;> linarith

end AppendixCCasimir

end Papers.arxiv_2307_09500
