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

public import Papers.arxiv_2307_09500.SingleSubgraph.FlavorBalanced

/-!
# Global `SU(N)` Symmetry and Single-Hole Ground-State Lemma (Eq. (10))

Global `SU(N)` flavor-rotation invariance of the `U = ∞` `SU(N)` Hubbard Hamiltonian and the
single-subgraph ground-state lemma across `SingleHoleSubspace` (Kim and Katsura,
`arXiv:2307.09500v1`, Section , Footnote 1, Eq. (10)).

## Main declarations

* `flavorRaiseLower_comp_hubbardOp`: `flavorRaiseLower a b` commutes with `hubbardOp G params`.
* `flavorPermOp`, `flavorPermOp_createOp`, `flavorPermOp_annihilateOp`, `flavorPermOp_hubbardOp`,
  `flavorPermOp_signedPermState`: flavor permutations `Π_π` (`π ∈ S_N`), commutation, action.
* `flavorBalanced_ground_state_is_flavorSinglet`: unique `FlavorBalancedSubspace` ground state.
* `subgraph_ground_state_flavor_singlet`: **Section II Main Lemma (Eq. (10))**, unique strictly
  positive `flavorSingletState` ground state of `hubbardOp G params` on `SingleHoleSubspace`.

## Source correspondence & errata

* `main.tex` (`arXiv:2307.09500v1`), .
* Source discrepancies: None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2307_09500

section Helpers

variable {V : Type*} {N : ℕ}

@[simp] private lemma ofLex_fst_mode (v : V) (a : Fin N) : (ofLex (modeIdx v a)).1 = v := rfl
@[simp] private lemma ofLex_snd_mode (v : V) (a : Fin N) : (ofLex (modeIdx v a)).2 = a := rfl
private lemma neg_one_pow_sq (m : ℕ) : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private lemma perm_sign_sq {M : ℕ} (π : Equiv.Perm (Fin M)) :
    (Equiv.Perm.sign π : ℝ) * (Equiv.Perm.sign π : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

private lemma card_filter_insert_erase {α : Type*} [DecidableEq α] {S : Finset α}
    {x y : α} (hy : y ∈ S) (hx : x ∉ S.erase y) (P : α → Prop) [DecidablePred P] :
    (P x → P y → ((insert x (S.erase y)).filter P).card = (S.filter P).card) ∧
    (¬ P x → ¬ P y → ((insert x (S.erase y)).filter P).card = (S.filter P).card) := by
  have hx_er : x ∉ (S.erase y).filter P := fun h ↦ hx (Finset.mem_filter.mp h).1
  exact ⟨fun hx h ↦ by rw [Finset.filter_insert, ite_eq_left hx, Finset.card_insert_of_notMem hx_er,
      Finset.filter_erase, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hy, h⟩)],
    fun hx h ↦ by rw [Finset.filter_insert, ite_eq_right hx, Finset.filter_erase,
      Finset.erase_eq_of_notMem fun hmem ↦ h (Finset.mem_filter.mp hmem).2]⟩

private lemma occProfile_insert_erase_same_site [LinearOrder V] (k : V) (a b : Fin N)
    {S : Finset (V ×ₗ Fin N)} (hb : modeIdx k b ∈ S) (ha : modeIdx k a ∉ S.erase (modeIdx k b)) :
    occProfile (insert (modeIdx k a) (S.erase (modeIdx k b))) = occProfile S := by
  classical
  ext v; have hc := card_filter_insert_erase hb ha (fun p ↦ (ofLex p).1 = v)
  exact if h : v = k then hc.1 h.symm h.symm else hc.2 (Ne.symm h) (Ne.symm h)

private lemma create_annihilate_comm [LinearOrder V] (i j k l : V) (a b c d : Fin N) :
    (createOp (N := N) i a ∘ₗ annihilateOp j b) ∘ₗ (createOp k c ∘ₗ annihilateOp l d) -
      (createOp k c ∘ₗ annihilateOp l d) ∘ₗ (createOp i a ∘ₗ annihilateOp j b) =
    (if (j, b) = (k, c) then createOp i a ∘ₗ annihilateOp l d else 0) -
      (if (l, d) = (i, a) then createOp k c ∘ₗ annihilateOp j b else 0) := by
  classical
  refine LinearMap.ext fun ψ ↦ ?_
  have h1 := LinearMap.congr_fun
    (annihilateOp_comp_createOp_anticomm (V := V) j k b c) (annihilateOp l d ψ)
  have h2 := LinearMap.congr_fun
    (annihilateOp_comp_createOp_anticomm (V := V) l i d a) (annihilateOp j b ψ)
  have hc := LinearMap.congr_fun
    (createOp_comp_createOp_anticomm (V := V) i k a c) (annihilateOp l d (annihilateOp j b ψ))
  have ha := LinearMap.congr_fun (annihilateOp_comp_annihilateOp_anticomm (V := V) j l b d) ψ
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at h1 h2 hc ha ⊢
  rw [eq_sub_of_add_eq h1, map_sub, eq_neg_of_add_eq_zero_left ha, map_neg, map_neg,
    eq_neg_of_add_eq_zero_left hc, neg_neg, eq_sub_of_add_eq' h2, map_sub]
  by_cases hjb : (j, b) = (k, c) <;> by_cases hld : (l, d) = (i, a) <;>
    simp only [hjb, hld, ↓reduceIte, map_zero, LinearMap.comp_apply, LinearMap.zero_apply] <;> abel

end Helpers

section SUSymmetry

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

private lemma fockBasis_linMap_ext {L₁ L₂ : FockSpace V N →ₗ[ℝ] FockSpace V N}
    (h : ∀ S : Finset (V ×ₗ Fin N), L₁ (fockBasis S) = L₂ (fockBasis S)) : L₁ = L₂ :=
  LinearMap.ext fun ψ ↦ by
    rw [← fockBasis.sum_repr ψ, map_sum, map_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [map_smul, map_smul, h S]

private lemma hubbardOp_comm_of_pieces (G : SimpleGraph V) (params : HubbardParams G)
    (T : Module.End ℝ (FockSpace V N)) (hg : ∀ ψ, T (gutzwillerProj ψ) = gutzwillerProj (T ψ))
    (hd : ∀ ψ, T (densityInteractionOp params.Vpot ψ) = densityInteractionOp params.Vpot (T ψ))
    (hh : ∀ u w ψ, T (hoppingOp params.t u w ψ) = hoppingOp params.t u w (T ψ))
    (ψ : FockSpace V N) : T (hubbardOp G params ψ) = hubbardOp G params (T ψ) := by
  rw [hubbardOp_def, LinearMap.add_apply, map_add, LinearMap.add_apply]
  refine congr_arg₂ (· + ·) ?_ (by dsimp only [LinearMap.comp_apply]; rw [hg, hd, hg])
  rw [totalHoppingOp_def, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine congr_arg ((1 / 2 : ℝ) • ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; by_cases hadj : G.Adj u w
  · rw [ite_eq_left hadj, projHoppingOp_def]; dsimp only [LinearMap.comp_apply]; rw [hg, hh, hg]
  · simp [hadj]

private lemma flavorRaiseLower_comp_hoppingOp (t : V → V → ℝ) (u w : V) (a b : Fin N) :
    flavorRaiseLower a b ∘ₗ hoppingOp t u w = hoppingOp t u w ∘ₗ flavorRaiseLower a b := by
  classical
  refine LinearMap.ext fun ψ ↦ ?_; rw [← sub_eq_zero]
  simp only [LinearMap.comp_apply, flavorRaiseLower_apply, hoppingOp_apply, map_smul, map_sum,
    map_add, ← Finset.smul_sum, ← smul_sub]
  have haux (x y : V) : (∑ c : Fin N, ∑ k : V,
      (createOp k a (annihilateOp k b (createOp x c (annihilateOp y c ψ))) -
        createOp x c (annihilateOp y c (createOp k a (annihilateOp k b ψ))))) = 0 := by
    have hcomm (c : Fin N) (k : V) := LinearMap.congr_fun (create_annihilate_comm k k x y a b c c) ψ
    simp only [LinearMap.sub_apply, LinearMap.comp_apply,
      apply_ite (fun f : Module.End ℝ (FockSpace V N) ↦ f ψ), LinearMap.zero_apply] at hcomm
    simp_rw [hcomm, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single b (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
        (by simp), Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
        (by simp), Finset.sum_eq_single x (fun _ _ h ↦ by simp [h]) (by simp),
      Finset.sum_eq_single y (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
  have h12 := congr_arg₂ (· + ·) (haux u w) (haux w u)
  rw [add_zero, ← Finset.sum_add_distrib] at h12
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, show (∑ c : Fin N,
      ((∑ k : V, createOp k a (annihilateOp k b (createOp u c (annihilateOp w c ψ))) +
        ∑ k : V, createOp k a (annihilateOp k b (createOp w c (annihilateOp u c ψ)))) -
       ∑ k : V, (createOp u c (annihilateOp w c (createOp k a (annihilateOp k b ψ))) +
        createOp w c (annihilateOp u c (createOp k a (annihilateOp k b ψ)))))) = 0 by
    rw [← h12]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; abel, smul_zero]

private lemma gutzwillerProj_fockBasis_occ (S : Finset (V ×ₗ Fin N)) :
    gutzwillerProj (fockBasis S) =
      (@ite ℝ (∀ i : V, occProfile S i ≤ 1) (Classical.propDecidable _) 1 0) • fockBasis S := by
  classical
  rw [gutzwillerProj_fockBasis]; by_cases h : IsSingleOccupancy S
  · have hp : ∀ i : V, occProfile S i ≤ 1 := h; rw [ite_eq_left h, ite_eq_left hp, one_smul]
  · have hp : ¬ ∀ i : V, occProfile S i ≤ 1 := h; rw [ite_eq_right h, ite_eq_right hp, zero_smul]

private lemma flavorRaiseLower_diag_fockBasis (f : (V → ℕ) → ℝ) (a b : Fin N)
    (T : Module.End ℝ (FockSpace V N))
    (hT : ∀ S : Finset (V ×ₗ Fin N), T (fockBasis S) = f (occProfile S) • fockBasis S) :
    flavorRaiseLower a b ∘ₗ T = T ∘ₗ flavorRaiseLower a b := by
  classical
  refine fockBasis_linMap_ext (L₁ := flavorRaiseLower a b ∘ₗ T) (L₂ := T ∘ₗ flavorRaiseLower a b)
    fun S ↦ ?_
  simp only [LinearMap.comp_apply, flavorRaiseLower_apply, hT, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [annihilateOp_fockBasis]
  by_cases hb : modeIdx k b ∈ S; swap; · simp [hb]
  simp only [hb, ↓reduceIte, map_smul, createOp_fockBasis]
  by_cases ha : modeIdx k a ∈ S.erase (modeIdx k b); · simp [ha]
  simp only [ha, ↓reduceIte, map_smul, hT, occProfile_insert_erase_same_site k a b hb ha,
    smul_smul]; congr 1; ring

/-- Global flavor operators `flavorRaiseLower a b` commute with `hubbardOp G params`
(Footnote 1). -/
theorem flavorRaiseLower_comp_hubbardOp (G : SimpleGraph V) (params : HubbardParams G)
    (a b : Fin N) :
    flavorRaiseLower a b ∘ₗ hubbardOp G params = hubbardOp G params ∘ₗ flavorRaiseLower a b := by
  classical
  exact LinearMap.ext fun ψ ↦ hubbardOp_comm_of_pieces G params (flavorRaiseLower a b)
    (LinearMap.congr_fun <| flavorRaiseLower_diag_fockBasis
      (fun p ↦ @ite ℝ (∀ i : V, p i ≤ 1) (Classical.propDecidable _) 1 0)
      a b gutzwillerProj gutzwillerProj_fockBasis_occ)
    (LinearMap.congr_fun <| flavorRaiseLower_diag_fockBasis params.Vpot a b
      (densityInteractionOp params.Vpot) (densityInteractionOp_fockBasis params.Vpot))
    (fun u w ↦ LinearMap.congr_fun (flavorRaiseLower_comp_hoppingOp params.t u w a b)) ψ

private def permMode (π : Equiv.Perm (Fin N)) (p : V ×ₗ Fin N) : V ×ₗ Fin N :=
  toLex ((ofLex p).1, π (ofLex p).2)

omit [Fintype V] [LinearOrder V] in
private lemma permMode_inj (π : Equiv.Perm (Fin N)) : Function.Injective (permMode (V := V) π) :=
  fun _ _ h ↦ ofLex_inj.mp (Prod.ext (congr_arg (fun r ↦ (ofLex r).1) h)
    (π.injective (congr_arg (fun r ↦ (ofLex r).2) h)))

/-- Global flavor permutation algebra automorphism `Π_π` (`π : Equiv.Perm (Fin N)`). -/
noncomputable def flavorPermOp (π : Equiv.Perm (Fin N)) : FockSpace V N →ₐ[ℝ] FockSpace V N :=
  ExteriorAlgebra.map (LinearMap.funLeft ℝ ℝ (permMode π.symm))

omit [Fintype V] in
/-- Action of `flavorPermOp π` on a creation operator `createOp i a`. -/
theorem flavorPermOp_createOp (π : Equiv.Perm (Fin N)) (i : V) (a : Fin N) (ψ : FockSpace V N) :
    flavorPermOp π (createOp i a ψ) = createOp i (π a) (flavorPermOp π ψ) := by
  classical
  rw [createOp_apply, createOp_apply, map_mul, flavorPermOp, ExteriorAlgebra.map_apply_ι]
  congr 2; ext q; simp only [LinearMap.funLeft_apply, Pi.single_apply]
  have hiff : permMode π.symm q = modeIdx i a ↔ q = modeIdx i (π a) :=
    ⟨fun h ↦ ofLex_inj.mp (Prod.ext (congr_arg (fun r ↦ (ofLex r).1) h)
      ((π.symm_apply_eq).mp (congr_arg (fun r ↦ (ofLex r).2) h))),
     fun h ↦ by rw [h]; exact ofLex_inj.mp (Prod.ext rfl (π.symm_apply_apply a))⟩
  simp [hiff]

omit [Fintype V] in
/-- Action of `flavorPermOp π` on an annihilation operator `annihilateOp i a`. -/
theorem flavorPermOp_annihilateOp [Finite V] (π : Equiv.Perm (Fin N))
    (i : V) (a : Fin N) (ψ : FockSpace V N) :
    flavorPermOp π (annihilateOp i a ψ) = annihilateOp i (π a) (flavorPermOp π ψ) := by
  classical
  let _ := Fintype.ofFinite V
  refine LinearMap.congr_fun (fockBasis_linMap_ext (L₁ := (flavorPermOp π).toLinearMap ∘ₗ
      annihilateOp i a) (L₂ := annihilateOp i (π a) ∘ₗ (flavorPermOp π).toLinearMap) fun S ↦ ?_) ψ
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  induction S using Finset.induction_on with
  | empty => rw [fockBasis_empty, annihilateOp_vacuum, map_zero, vacuum_def, map_one,
      ← vacuum_def, annihilateOp_vacuum]
  | @insert p T hp ih =>
    have hcre := createOp_fockBasis (ofLex p).1 (ofLex p).2 T
    rw [show modeIdx (ofLex p).1 (ofLex p).2 = p from rfl, ite_eq_right hp] at hcre
    have hanti := LinearMap.congr_fun (annihilateOp_comp_createOp_anticomm (V := V) i
      (ofLex p).1 a (ofLex p).2) (fockBasis T)
    have hanti' := LinearMap.congr_fun (annihilateOp_comp_createOp_anticomm (V := V) i
      (ofLex p).1 (π a) (π (ofLex p).2)) (flavorPermOp π (fockBasis T))
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at hanti hanti'
    have hp_iff : (i, a) = ((ofLex p).1, (ofLex p).2) ↔
        (i, π a) = ((ofLex p).1, π (ofLex p).2) := by simp only [Prod.mk.injEq, π.injective.eq_iff]
    rw [show fockBasis (insert p T) = ((-1 : ℝ) ^ (T.filter (· < p)).card) •
        createOp (ofLex p).1 (ofLex p).2 (fockBasis T) by
      rw [hcre, smul_smul, neg_one_pow_sq, one_smul], map_smul, map_smul, eq_sub_of_add_eq hanti,
      map_sub, flavorPermOp_createOp, ih, map_smul, flavorPermOp_createOp, map_smul,
      eq_sub_of_add_eq hanti']
    by_cases hcond : (i, a) = ((ofLex p).1, (ofLex p).2) <;> simp [hcond, ← hp_iff]

private lemma flavorPermOp_fockBasis (π : Equiv.Perm (Fin N)) (S : Finset (V ×ₗ Fin N)) :
    ∃ ε : ℝ, (IsSingleOccupancy S → ε = 1) ∧
      flavorPermOp π (fockBasis S) = ε • fockBasis (S.image (permMode π)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ ↦ rfl, by simp [fockBasis_empty, vacuum_def]⟩
  | @insert p T hp ih =>
    obtain ⟨ε, hε_s, hT⟩ := ih; have hcre := createOp_fockBasis (ofLex p).1 (ofLex p).2 T
    rw [show modeIdx (ofLex p).1 (ofLex p).2 = p from rfl, ite_eq_right hp] at hcre
    have hstep := congr_arg (fun ψ ↦ ((-1 : ℝ) ^ (T.filter (· < p)).card) • flavorPermOp π ψ) hcre
    have hnot' : permMode π p ∉ T.image (permMode π) := fun h ↦ by
      obtain ⟨q, hqT, hqp⟩ := Finset.mem_image.mp h; exact hp ((permMode_inj π hqp) ▸ hqT)
    rw [map_smul, smul_smul, neg_one_pow_sq, one_smul, flavorPermOp_createOp, hT, map_smul,
      createOp_fockBasis, show modeIdx (ofLex p).1 (π (ofLex p).2) = permMode π p from rfl,
      ite_eq_right hnot', smul_smul, smul_smul, ← Finset.image_insert] at hstep
    refine ⟨_, fun hS ↦ ?_, hstep.symm⟩
    have hT_s : IsSingleOccupancy T := fun v ↦ (Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.subset_insert p T))).trans (hS v)
    rw [Finset.filter_image, Finset.card_image_of_injective _ (permMode_inj π),
      show T.filter (fun r ↦ permMode π r < permMode π p) = T.filter (· < p) by
        refine Finset.filter_congr fun r hr ↦ ?_
        have hne : (ofLex r).1 ≠ (ofLex p).1 := fun h1 ↦ hp (Finset.card_le_one.mp
          (hS (ofLex p).1) r (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hr, h1⟩)
          p (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, rfl⟩) ▸ hr)
        have hrp : r < p ↔ (ofLex r).1 < (ofLex p).1 ∨
            (ofLex r).1 = (ofLex p).1 ∧ (ofLex r).2 < (ofLex p).2 := by
          rw [← toLex_ofLex r, ← toLex_ofLex p]; exact Prod.Lex.toLex_lt_toLex
        simp only [permMode, Prod.Lex.toLex_lt_toLex, hrp, hne, false_and, or_false],
      hε_s hT_s, mul_one, neg_one_pow_sq]

private lemma flavorPermOp_diag_fockBasis (f : (V → ℕ) → ℝ) (π : Equiv.Perm (Fin N))
    (T : Module.End ℝ (FockSpace V N))
    (hT : ∀ S : Finset (V ×ₗ Fin N), T (fockBasis S) = f (occProfile S) • fockBasis S)
    (ψ : FockSpace V N) : flavorPermOp π (T ψ) = T (flavorPermOp π ψ) :=
  LinearMap.congr_fun (fockBasis_linMap_ext (L₁ := (flavorPermOp π).toLinearMap ∘ₗ T)
    (L₂ := T ∘ₗ (flavorPermOp π).toLinearMap) fun S ↦ by
      classical
      obtain ⟨_, _, hperm⟩ := flavorPermOp_fockBasis π S
      have hocc : occProfile (S.image (permMode π)) = occProfile S := by
        ext v; change ({p ∈ S.image (permMode π) | (ofLex p).1 = v}).card =
          ({p ∈ S | (ofLex p).1 = v}).card
        rw [Finset.filter_image, Finset.card_image_of_injective _ (permMode_inj π)]; rfl
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hT, map_smul, hperm, hocc,
        smul_smul, mul_comm]) ψ

/-- Global flavor permutation operators `flavorPermOp π` commute with `hubbardOp G params`. -/
theorem flavorPermOp_hubbardOp (G : SimpleGraph V) (params : HubbardParams G)
    (π : Equiv.Perm (Fin N)) (ψ : FockSpace V N) :
    flavorPermOp π (hubbardOp G params ψ) = hubbardOp G params (flavorPermOp π ψ) := by
  classical
  refine hubbardOp_comm_of_pieces G params (flavorPermOp π).toLinearMap
    (flavorPermOp_diag_fockBasis
      (fun p ↦ @ite ℝ (∀ i : V, p i ≤ 1) (Classical.propDecidable _) 1 0) π
      gutzwillerProj gutzwillerProj_fockBasis_occ)
    (flavorPermOp_diag_fockBasis params.Vpot π (densityInteractionOp params.Vpot)
      (densityInteractionOp_fockBasis params.Vpot)) (fun u w φ ↦ ?_) ψ
  simp only [AlgHom.toLinearMap_apply, hoppingOp_apply, map_smul, map_sum, map_add,
    flavorPermOp_createOp, flavorPermOp_annihilateOp]
  congr 1; exact Equiv.sum_comp π fun a ↦
    createOp u a (annihilateOp w a (flavorPermOp π φ)) +
      createOp w a (annihilateOp u a (flavorPermOp π φ))

private lemma mem_permSingleHoleState_toModeSet_iff (e : Fin (N + 1) ≃o V)
    (ρ : Equiv.Perm (Fin (N + 1))) (p : V ×ₗ Fin N) :
    p ∈ (permSingleHoleState e id ρ).toModeSet ↔ ρ (e.symm (ofLex p).1) = Fin.succ (ofLex p).2 := by
  rw [SingleHoleState.mem_toModeSet, permSingleHoleState_occ]
  rcases Fin.eq_zero_or_eq_succ (ρ (e.symm (ofLex p).1)) with h | ⟨m, h⟩ <;>
    simp [h, (Fin.succ_ne_zero _).symm]

/-- Action of `flavorPermOp π` on a signed permutation basis state `|σ⟩`. -/
theorem flavorPermOp_signedPermState (e : Fin (N + 1) ≃o V) (π : Equiv.Perm (Fin N))
    (σ : Equiv.Perm (Fin (N + 1))) :
    flavorPermOp π (signedPermState e id σ) =
      (Equiv.Perm.sign π : ℝ) • signedPermState e id (extendPerm0 π * σ) := by
  classical
  obtain ⟨_, hε1, hperm⟩ := flavorPermOp_fockBasis π (permSingleHoleState e id σ).toModeSet
  rw [hε1 (permSingleHoleState e id σ).isSingleHoleConfig_toModeSet.1, one_smul] at hperm
  have himg : (permSingleHoleState e id σ).toModeSet.image (permMode π) =
      (permSingleHoleState e id (extendPerm0 π * σ)).toModeSet := by
    ext p; simp only [Finset.mem_image, mem_permSingleHoleState_toModeSet_iff, Equiv.Perm.mul_apply]
    refine ⟨fun ⟨q, hq, hqp⟩ ↦ by subst hqp; simp [permMode, hq], fun hp ↦
      ⟨permMode π.symm p, by
        simp only [permMode, ofLex_toLex]; exact (extendPerm0 π).injective (by simpa using hp),
        ofLex_inj.mp (Prod.ext rfl (π.apply_symm_apply _))⟩⟩
  rw [signedPermState_def, signedPermState_def, map_smul, hperm, himg, smul_smul]; congr 1
  rw [permSignFactor_def, permSignFactor_def, show (extendPerm0 π * σ).symm 0 = σ.symm 0 from
    (Equiv.symm_apply_eq _).mpr (by simp), map_mul, sign_extendPerm0, Units.val_mul, Int.cast_mul]
  linear_combination
    -((-1 : ℝ) ^ ((σ.symm 0 : Fin (N + 1)) : ℕ) * (Equiv.Perm.sign σ : ℝ)) * perm_sign_sq π

/-- On `FlavorBalancedSubspace`, the unique ground state of `hubbardOp G params` is a strictly
positive linear combination of `flavorSingletState e i`. -/
theorem flavorBalanced_ground_state_is_flavorSinglet (G : SimpleGraph V)
    (params : HubbardParams G) (e : Fin (N + 1) ≃o V)
    (hconn : SatisfiesConnectivityCondition G e) :
    ∃ A_sing : Fin (N + 1) → ℝ, (∀ i, 0 < A_sing i) ∧
      hubbardOp G params (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) =
        flavorBalancedGroundEnergy G params e •
          (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) ∧
      (∀ ψ ∈ FlavorBalancedSubspace (V := V) (N := N),
        hubbardOp G params ψ = flavorBalancedGroundEnergy G params e • ψ →
        ∃ c : ℝ, ψ = c • ∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) := by
  obtain ⟨A, hA_pos, hHA, _, huniq⟩ := existsUnique_flavorBalanced_ground_state G params e hconn
  let Ψ₀ : FockSpace V N := ∑ σ : Equiv.Perm (Fin (N + 1)), A σ • signedPermState e id σ
  have hHΨ₀ : hubbardOp G params Ψ₀ = flavorBalancedGroundEnergy G params e • Ψ₀ := by
    simp only [Ψ₀]; rw [hubbardOp_sum_signedPermState, hHA, Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [smul_smul]
  have hcoeff (w : Equiv.Perm (Fin (N + 1)) → ℝ)
      (hw : hubbardOp G params (∑ τ, w τ • signedPermState e id τ) =
        flavorBalancedGroundEnergy G params e • ∑ τ, w τ • signedPermState e id τ) :
      ∃ c : ℝ, w = c • A := by
    rw [hubbardOp_sum_signedPermState, Finset.smul_sum, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at hw; simp_rw [smul_smul, ← sub_smul] at hw
    exact huniq w (funext fun τ ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
      (linearIndependent_signedPermState e) _ hw τ))
  have hinv (π : Equiv.Perm (Fin N)) (σ : Equiv.Perm (Fin (N + 1))) :
      A (extendPerm0 π * σ) = A σ := by
    have hperm_Ψ₀ : flavorPermOp π Ψ₀ = ∑ τ : Equiv.Perm (Fin (N + 1)),
        ((Equiv.Perm.sign π : ℝ) * A ((extendPerm0 π)⁻¹ * τ)) • signedPermState e id τ := by
      simp only [Ψ₀, map_sum, map_smul, flavorPermOp_signedPermState, smul_smul]
      exact Fintype.sum_equiv (Equiv.mulLeft (extendPerm0 π)) _ _ fun ρ ↦ by
        simp [Equiv.coe_mulLeft, mul_comm]
    have hH_perm : hubbardOp G params (flavorPermOp π Ψ₀) =
        flavorBalancedGroundEnergy G params e • flavorPermOp π Ψ₀ := by
      rw [← flavorPermOp_hubbardOp, hHΨ₀, map_smul]
    rw [hperm_Ψ₀] at hH_perm; obtain ⟨c, hc⟩ := hcoeff _ hH_perm
    have hsum : (Equiv.Perm.sign π : ℝ) * ∑ τ, A τ = c * ∑ τ, A τ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Fintype.sum_equiv (Equiv.mulLeft (extendPerm0 π)⁻¹)
        _ _ (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_; have h := congrFun hc τ
      simp only [Pi.smul_apply, smul_eq_mul, Equiv.coe_mulLeft] at h ⊢; exact h
    have hsum_pos : 0 < ∑ τ, A τ := Finset.sum_pos (fun τ _ ↦ hA_pos τ) Finset.univ_nonempty
    have hrel := congrFun hc (extendPerm0 π * σ)
    rw [mul_right_cancel₀ hsum_pos.ne' hsum.symm, inv_mul_cancel_left] at hrel
    exact (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (perm_sign_sq π)) hrel).symm
  obtain ⟨A_sing, hA_sing_pos, hΨ₀_sing⟩ := exists_pos_eq_sum_flavorSingletState e hA_pos hinv
  refine ⟨A_sing, hA_sing_pos, hΨ₀_sing ▸ hHΨ₀, fun ψ hψ hHψ ↦ ?_⟩
  rw [flavorBalancedSubspace_eq_span_signedPermState e,
    Submodule.mem_span_range_iff_exists_fun] at hψ
  obtain ⟨w, rfl⟩ := hψ; obtain ⟨c, rfl⟩ := hcoeff w hHψ; refine ⟨c, ?_⟩
  rw [← hΨ₀_sing, Finset.smul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, smul_smul]

private def flavorCounts (S : Finset (V ×ₗ Fin N)) (a : Fin N) : ℕ :=
  by classical exact (S.filter (fun p ↦ (ofLex p).2 = a)).card
private noncomputable def FlavorSectorSubspace (n : Fin N → ℕ) : Submodule ℝ (FockSpace V N) :=
  Submodule.span ℝ
    {fockBasis S | (S : Finset (V ×ₗ Fin N)) (_ : IsSingleHoleConfig S ∧ flavorCounts S = n)}

omit [Fintype V] [LinearOrder V] in
private lemma sum_flavorCounts (S : Finset (V ×ₗ Fin N)) :
    ∑ a : Fin N, flavorCounts S a = S.card := by
  classical
  simp only [flavorCounts]; rw [← Finset.card_biUnion]
  · congr 1; ext p; simp
  · exact fun _ _ _ _ hab ↦ Finset.disjoint_left.mpr fun _ hpa hpb ↦ by
      simp only [Finset.mem_filter] at hpa hpb; exact hab (hpa.2.symm.trans hpb.2)

private lemma span_mem_eq_zero {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {P : Finset (V ×ₗ Fin N) → Prop} (f : FockSpace V N →ₗ[ℝ] M) {φ : FockSpace V N}
    (hφ : φ ∈ Submodule.span ℝ {fockBasis S | (S : Finset (V ×ₗ Fin N)) (_ : P S)})
    (hf : ∀ S, P S → f (fockBasis S) = 0) : f φ = 0 :=
  Submodule.span_induction (by rintro _ ⟨S, hS, rfl⟩; exact hf S hS) (map_zero f)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hφ

private lemma fockInner_eq_zero_of_flavorSectorSubspace {n m : Fin N → ℕ} (hnm : n ≠ m)
    {φ χ : FockSpace V N} (hφ : φ ∈ FlavorSectorSubspace n) (hχ : χ ∈ FlavorSectorSubspace m) :
    fockInner φ χ = 0 :=
  span_mem_eq_zero ⟨⟨fun a ↦ fockInner a χ, fun a b ↦ fockInner_add_left a b χ⟩,
    fun r a ↦ fockInner_smul_left r a χ⟩ hφ fun S ⟨_, hS⟩ ↦
    span_mem_eq_zero ⟨⟨fun b ↦ fockInner (fockBasis S) b, fockInner_add_right _⟩,
      fun r b ↦ fockInner_smul_right r _ b⟩ hχ fun T ⟨_, hT⟩ ↦ by
      change fockInner (fockBasis S) (fockBasis T) = 0
      rw [fockInner_fockBasis, ite_eq_right (fun h : S = T ↦ hnm (hS ▸ h ▸ hT))]

private lemma flavorCounts_hop_toModeSet (c : SingleHoleState V N) {u w : V}
    (hu : c.occ u ≠ none) (hw : c.hole = w) :
    flavorCounts (c.hop hu hw).toModeSet = flavorCounts c.toModeSet := by
  classical
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hu
  rw [show (c.hop hu hw).toModeSet = insert (modeIdx w b) (c.toModeSet.erase (modeIdx u b)) by
    simpa using SingleHoleState.toModeSet_hop c hb hw]
  have hwb : modeIdx w b ∉ c.toModeSet.erase (modeIdx u b) := fun h ↦ by
    have hm : c.occ w = some b := (SingleHoleState.mem_toModeSet _ _).mp (Finset.mem_of_mem_erase h)
    rw [← hw, c.occ_hole] at hm; cases hm
  ext a; simp only [flavorCounts]
  have hc := card_filter_insert_erase ((SingleHoleState.mem_toModeSet _ _).mpr hb) hwb
    (fun p ↦ (ofLex p).2 = a)
  exact if hba : b = a then by convert hc.1 hba hba else by convert hc.2 hba hba

private lemma hubbardOp_mem_flavorSectorSubspace (G : SimpleGraph V) (params : HubbardParams G)
    (n : Fin N → ℕ) {φ : FockSpace V N} (hφ : φ ∈ FlavorSectorSubspace n) :
    hubbardOp G params φ ∈ FlavorSectorSubspace n := by
  classical
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hφ
  rintro _ ⟨S, ⟨hS, rfl⟩, rfl⟩
  obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS
  rw [hubbardOp_def, LinearMap.add_apply]; refine Submodule.add_mem _ ?_ ?_
  · rw [totalHoppingOp_def, LinearMap.smul_apply, LinearMap.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun u _ ↦ ?_)
    rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun w _ ↦ ?_
    by_cases hadj : G.Adj u w; swap; · rw [ite_eq_right hadj]; exact Submodule.zero_mem _
    rw [ite_eq_left hadj, projHoppingOp_fockBasis_singleHole params.t (G.ne_of_adj hadj) c]
    split_ifs with h1 h2 <;> try exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,
        ⟨SingleHoleState.isSingleHoleConfig_toModeSet _, flavorCounts_hop_toModeSet c _ h1⟩, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,
        ⟨SingleHoleState.isSingleHoleConfig_toModeSet _, flavorCounts_hop_toModeSet c _ h2⟩, rfl⟩)
  · dsimp only [LinearMap.comp_apply]; rw [gutzwillerProj_fockBasis, ite_eq_left hS.1,
      densityInteractionOp_fockBasis, map_smul, gutzwillerProj_fockBasis, ite_eq_left hS.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨hS, rfl⟩, rfl⟩)

private lemma exists_flavorSector_decomp {ψ : FockSpace V N}
    (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    ∃ ψ_sec : (Fin N → ℕ) → FockSpace V N, (∀ n, ψ_sec n ∈ FlavorSectorSubspace n) ∧
      ψ = ∑ n ∈ (Finset.univ.image (flavorCounts (V := V) (N := N))), ψ_sec n := by
  classical
  have hnot_hole {S : Finset (V ×ₗ Fin N)} (hS : ¬ IsSingleHoleConfig S) : fockBasis.repr ψ S = 0 :=
    span_mem_eq_zero (Finsupp.lapply S ∘ₗ fockBasis.repr.toLinearMap) hψ fun T hT ↦ by
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply]
      rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right]; rintro rfl; exact hS hT
  let ψ_sec (n : Fin N → ℕ) : FockSpace V N := ∑ S ∈ Finset.univ.filter
    (fun S : Finset (V ×ₗ Fin N) ↦ IsSingleHoleConfig S ∧ flavorCounts S = n),
    fockBasis.repr ψ S • fockBasis S
  refine ⟨ψ_sec, fun n ↦ Submodule.sum_mem _ fun S hS ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨S, (Finset.mem_filter.mp hS).2, rfl⟩), ?_⟩
  rw [← fockBasis.sum_repr ψ, show (∑ S : Finset (V ×ₗ Fin N), fockBasis.repr ψ S • fockBasis S) =
      ∑ S ∈ Finset.univ.filter IsSingleHoleConfig, fockBasis.repr ψ S • fockBasis S by
    rw [← Finset.sum_subset (Finset.filter_subset IsSingleHoleConfig Finset.univ)]
    exact fun S _ hnot ↦ by
      rw [hnot_hole (fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), zero_smul],
    ← Finset.sum_fiberwise_of_maps_to (g := flavorCounts) (t := Finset.univ.image flavorCounts)
      (fun S _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ S))]
  exact Finset.sum_congr rfl fun n _ ↦ by
    dsimp only [ψ_sec]; congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma isSingleHoleConfig_flavorCounts_insert_erase {a b : Fin N} (hab : a ≠ b)
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleHoleConfig S) (hna : flavorCounts S a = 0)
    {k : V} (hkb : modeIdx k b ∈ S) :
    IsSingleHoleConfig (insert (modeIdx k a) (S.erase (modeIdx k b))) ∧
    flavorCounts (insert (modeIdx k a) (S.erase (modeIdx k b))) =
      Function.update (Function.update (flavorCounts S) a 1) b (flavorCounts S b - 1) := by
  classical
  have ha_not : modeIdx k a ∉ S.erase (modeIdx k b) := fun h ↦ by
    have : 0 < flavorCounts S a := by
      simp only [flavorCounts]; exact Finset.card_pos.mpr
        ⟨modeIdx k a, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase h, rfl⟩⟩
    omega
  refine ⟨⟨fun v ↦ ?_, ?_⟩, ?_⟩
  · have hocc := congrFun (occProfile_insert_erase_same_site k a b hkb ha_not) v
    change ({p ∈ insert (modeIdx k a) (S.erase (modeIdx k b)) | (ofLex p).1 = v}).card =
      ({p ∈ S | (ofLex p).1 = v}).card at hocc; rw [hocc]; exact hS.1 v
  · rw [Finset.card_insert_of_notMem ha_not, Finset.card_erase_add_one hkb]; exact hS.2
  · have ha_mem_not : modeIdx k a ∉ S := fun hm ↦
      ha_not (Finset.mem_erase.mpr ⟨fun heq ↦ hab (congr_arg (fun q ↦ (ofLex q).2) heq), hm⟩)
    ext c; simp only [flavorCounts, Finset.filter_insert, Finset.filter_erase,
      Function.update_apply, ofLex_snd_mode]
    by_cases hac : a = c
    · subst hac; have hna' : {p ∈ S | (ofLex p).2 = a}.card = 0 := by simpa [flavorCounts] using hna
      have hkb_not : modeIdx k b ∉ {p ∈ S | (ofLex p).2 = a} :=
        fun h ↦ hab.symm (Finset.mem_filter.mp h).2
      have hka_not : modeIdx k a ∉ {p ∈ S | (ofLex p).2 = a} :=
        fun h ↦ ha_mem_not (Finset.mem_filter.mp h).1
      simp only [↓reduceIte, hab]
      rw [Finset.erase_eq_of_notMem hkb_not, Finset.card_insert_of_notMem hka_not, hna']
    · by_cases hbc : b = c
      · subst hbc; simp only [hac, ↓reduceIte]
        rw [Finset.card_erase_of_mem (s := S.filter (fun p ↦ (ofLex p).2 = b))
          (Finset.mem_filter.mpr ⟨hkb, rfl⟩)]
      · have hkb_not : modeIdx k b ∉ {p ∈ S | (ofLex p).2 = c} :=
          fun h ↦ hbc (Finset.mem_filter.mp h).2
        simp only [hac, Ne.symm hbc, Ne.symm hac, ↓reduceIte, Finset.erase_eq_of_notMem hkb_not]

private lemma flavorRaiseLower_sector_step {a b : Fin N} {n : Fin N → ℕ}
    (hna : n a = 0) (hnb : 2 ≤ n b) {φ : FockSpace V N} (hφ : φ ∈ FlavorSectorSubspace n) :
    flavorRaiseLower a b φ ∈
        FlavorSectorSubspace (Function.update (Function.update n a 1) b (n b - 1)) ∧
      flavorRaiseLower b a (flavorRaiseLower a b φ) = (n b : ℝ) • φ := by
  classical
  have hab : a ≠ b := fun h ↦ by subst h; omega
  refine Submodule.span_induction ?_ ⟨by simp, by simp⟩
    (fun _ _ _ _ hx hy ↦ ⟨by rw [map_add]; exact Submodule.add_mem _ hx.1 hy.1,
      by rw [map_add, map_add, hx.2, hy.2, smul_add]⟩)
    (fun r _ _ hx ↦ ⟨by rw [map_smul]; exact Submodule.smul_mem _ r hx.1,
      by rw [map_smul, map_smul, hx.2, smul_comm]⟩) hφ
  rintro _ ⟨S, ⟨hS_hole, rfl⟩, rfl⟩
  have ha_not_S (k : V) (hk : modeIdx k a ∈ S) : False := by
    have : 0 < flavorCounts S a := by
      simp only [flavorCounts]; exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    omega
  have hterm (k : V) : createOp k a (annihilateOp k b (fockBasis S)) =
      if modeIdx k b ∈ S then ((-1 : ℝ) ^ (S.filter (· < modeIdx k b)).card *
        (-1 : ℝ) ^ ((S.erase (modeIdx k b)).filter (· < modeIdx k a)).card) •
        fockBasis (insert (modeIdx k a) (S.erase (modeIdx k b))) else 0 := by
    rw [annihilateOp_fockBasis]; by_cases hkb : modeIdx k b ∈ S; swap; · simp [hkb]
    have hka_not : modeIdx k a ∉ S.erase (modeIdx k b) :=
      fun h ↦ ha_not_S k (Finset.mem_of_mem_erase h)
    simp only [hkb, ↓reduceIte, map_smul, createOp_fockBasis, hka_not, smul_smul]
  refine ⟨?_, ?_⟩
  · rw [flavorRaiseLower_apply]; refine Submodule.sum_mem _ fun k _ ↦ ?_; rw [hterm]
    by_cases hkb : modeIdx k b ∈ S; swap; · rw [ite_eq_right hkb]; exact Submodule.zero_mem _
    rw [ite_eq_left hkb]; exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, isSingleHoleConfig_flavorCounts_insert_erase hab hS_hole hna hkb, rfl⟩)
  · rw [flavorRaiseLower_apply]
    conv_lhs => arg 2; ext k; rw [flavorRaiseLower_apply, map_sum, map_sum]
    have hstep_k (k : V) : (∑ j : V, createOp j b (annihilateOp j a
        (createOp k a (annihilateOp k b (fockBasis S))))) =
        if modeIdx k b ∈ S then fockBasis S else 0 := by
      rw [hterm k]; by_cases hkb : modeIdx k b ∈ S; swap
      · simp only [ite_eq_right hkb]; exact Finset.sum_eq_zero fun j _ ↦ by
          change createOp j b (annihilateOp j a 0) = 0; rw [map_zero, map_zero]
      have hka_not : modeIdx k a ∉ S.erase (modeIdx k b) :=
        fun h ↦ ha_not_S k (Finset.mem_of_mem_erase h)
      rw [ite_eq_left hkb, ite_eq_left hkb, Finset.sum_eq_single k]
      · simp only [map_smul, annihilateOp_fockBasis, Finset.mem_insert_self, ↓reduceIte,
          Finset.erase_insert hka_not, createOp_fockBasis, Finset.notMem_erase,
          Finset.insert_erase hkb, smul_smul]
        rw [show ((insert (modeIdx k a) (S.erase (modeIdx k b))).filter (· < modeIdx k a)).card =
            ((S.erase (modeIdx k b)).filter (· < modeIdx k a)).card by
            rw [Finset.filter_insert, ite_eq_right (lt_irrefl _)],
          show ((S.erase (modeIdx k b)).filter (· < modeIdx k b)).card =
            (S.filter (· < modeIdx k b)).card by
            rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)],
          show ∀ u v : ℝ, u * v * v * u = (u * u) * (v * v) from fun u v ↦ by ring,
          neg_one_pow_sq, neg_one_pow_sq, one_mul, one_smul]
      · intro j _ hjk
        have hja_not : modeIdx j a ∉ insert (modeIdx k a) (S.erase (modeIdx k b)) := by
          simp only [Finset.mem_insert, Finset.mem_erase]; rintro (heq | ⟨_, hpS⟩)
          · exact hjk (congr_arg (fun p ↦ (ofLex p).1) heq)
          · exact ha_not_S j hpS
        rw [map_smul, annihilateOp_fockBasis, ite_eq_right hja_not, smul_zero, map_zero]
      · exact fun h ↦ absurd (Finset.mem_univ k) h
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ ↦ hstep_k k, ← Finset.sum_filter,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]; congr 1; rw [Nat.cast_inj]
    simp only [flavorCounts]; refine Finset.card_bij (fun k _ ↦ modeIdx k b)
      (fun _ hk ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, rfl⟩)
      (fun _ _ _ _ heq ↦ congr_arg (fun p ↦ (ofLex p).1) heq) fun p hp ↦ ?_
    obtain ⟨hpS, hpb⟩ := Finset.mem_filter.mp hp
    have hp_eq : modeIdx (ofLex p).1 b = p := ofLex_inj.mp (Prod.ext rfl hpb.symm)
    exact ⟨(ofLex p).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_eq.symm ▸ hpS⟩, hp_eq⟩

private lemma flavorRaiseLower_flavorSingletState_eq_zero (e : Fin (N + 1) ≃o V) (i : Fin (N + 1))
    {a b : Fin N} (hab : a ≠ b) : flavorRaiseLower b a (flavorSingletState e i) = 0 := by
  classical
  let s := extendPerm0 (Equiv.swap a b)
  let swapSet (τ : Equiv.Perm (Fin (N + 1))) : Finset (V ×ₗ Fin N) :=
    insert (modeIdx (e (τ.symm (Fin.succ a))) b)
      ((permSingleHoleState e id τ).toModeSet.erase (modeIdx (e (τ.symm (Fin.succ a))) a))
  have hsingle (ρ : Equiv.Perm (Fin (N + 1))) :
      flavorRaiseLower b a (fockBasis (permSingleHoleState e id ρ).toModeSet) =
        fockBasis (swapSet ρ) := by
    set S := (permSingleHoleState e id ρ).toModeSet; set k := ρ.symm (Fin.succ a)
    have hka : modeIdx (e k) a ∈ S := by simp [S, SingleHoleState.mem_toModeSet, k]
    have hkb_not : modeIdx (e k) b ∉ S.erase (modeIdx (e k) a) := fun hmem ↦ by
      have hm := (mem_permSingleHoleState_toModeSet_iff e ρ _).mp (Finset.mem_of_mem_erase hmem)
      simp only [ofLex_fst_mode, ofLex_snd_mode, e.symm_apply_apply, k, Equiv.apply_symm_apply,
        Fin.succ_inj] at hm; exact hab hm
    rw [flavorRaiseLower_apply, ← Fintype.sum_equiv e
      (fun r ↦ createOp (e r) b (annihilateOp (e r) a (fockBasis S)))
      (fun v ↦ createOp v b (annihilateOp v a (fockBasis S))) (fun _ ↦ rfl), Finset.sum_eq_single k]
    · rw [annihilateOp_fockBasis, ite_eq_left hka, map_smul, createOp_fockBasis,
        ite_eq_right hkb_not, smul_smul]
      have hlt_iff {c : Fin N} {p : V ×ₗ Fin N} (hp : p ∈ S) (hne : p ≠ modeIdx (e k) a) :
          p < modeIdx (e k) c ↔ (ofLex p).1 < e k := by
        have h1 : (ofLex p).1 ≠ e k := fun h1 ↦ hne <| Finset.card_le_one.mp
          ((permSingleHoleState e id ρ).isSingleHoleConfig_toModeSet.1 (e k)) p
          (Finset.mem_filter.mpr ⟨hp, h1⟩) (modeIdx (e k) a) (Finset.mem_filter.mpr ⟨hka, rfl⟩)
        rw [← toLex_ofLex p]; exact ⟨fun h ↦ (Prod.Lex.toLex_lt_toLex.mp h).elim id
          (fun h2 ↦ absurd h2.1 h1), fun h ↦ Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)⟩
      rw [show (S.erase (modeIdx (e k) a)).filter (· < modeIdx (e k) b) =
          S.filter (· < modeIdx (e k) a) by
        ext p; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨hne, hp⟩, hlt⟩ ↦ ⟨hp, (hlt_iff hp hne).mpr ((hlt_iff hp hne).mp hlt)⟩,
          fun ⟨hp, hlt⟩ ↦ let hne : p ≠ modeIdx (e k) a := fun h ↦ lt_irrefl _ (h ▸ hlt)
            ⟨⟨hne, hp⟩, (hlt_iff hp hne).mpr ((hlt_iff hp hne).mp hlt)⟩⟩, neg_one_pow_sq, one_smul]
    · intro r _ hrk
      have hnot_r : modeIdx (e r) a ∉ S := fun hr ↦ by
        have hocc := (mem_permSingleHoleState_toModeSet_iff e ρ _).mp hr
        simp only [ofLex_fst_mode, ofLex_snd_mode, e.symm_apply_apply] at hocc
        exact hrk ((Equiv.symm_apply_eq ρ).mpr hocc.symm).symm
      rw [annihilateOp_fockBasis, ite_eq_right hnot_r, map_zero]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  have hsub (σ : Equiv.Perm (Fin (N + 1))) : swapSet σ ⊆ swapSet (s * σ) := by
    intro p hp; set σ' := s * σ
    have hsymm_a : σ'.symm (Fin.succ a) = σ.symm (Fin.succ b) := by
      rw [Equiv.symm_apply_eq]; simp [σ', s]
    simp only [swapSet, hsymm_a, Finset.mem_insert, Finset.mem_erase,
      mem_permSingleHoleState_toModeSet_iff, σ', s, Equiv.Perm.mul_apply] at hp ⊢
    rcases hp with rfl | ⟨hne, hp⟩
    · exact Or.inr ⟨fun heq ↦ hab (congr_arg (fun q ↦ (ofLex q).2) heq).symm, by simp⟩
    · have hfst_p : (ofLex p).1 = e (σ.symm (Fin.succ (ofLex p).2)) := by
        simpa using (congr_arg e ((Equiv.symm_apply_eq σ).mpr hp.symm)).symm
      have hma : (ofLex p).2 ≠ a := fun heq ↦
        hne (ofLex_inj.mp (Prod.ext (by rw [hfst_p, heq]; rfl) heq))
      by_cases hmb : (ofLex p).2 = b
      · left; exact ofLex_inj.mp (Prod.ext (by rw [hfst_p, hmb]; rfl) hmb)
      · exact Or.inr ⟨fun heq ↦ hmb (by
          have h1 : e.symm (ofLex p).1 = σ.symm (Fin.succ b) := by
            simpa using congr_arg (fun q ↦ e.symm (ofLex q).1) heq
          rw [h1, Equiv.apply_symm_apply, Fin.succ_inj] at hp; exact hp.symm),
          by rw [hp, extendPerm0_succ, Equiv.swap_apply_of_ne_of_ne hma hmb]⟩
  have hpair (σ : Equiv.Perm (Fin (N + 1))) : flavorRaiseLower b a (signedPermState e id σ) +
      flavorRaiseLower b a (signedPermState e id (s * σ)) = 0 := by
    have hfock_eq : flavorRaiseLower b a (fockBasis (permSingleHoleState e id σ).toModeSet) =
        flavorRaiseLower b a (fockBasis (permSingleHoleState e id (s * σ)).toModeSet) := by
      rw [hsingle, hsingle]; congr 1; refine Finset.Subset.antisymm (hsub σ) ?_
      have hback := hsub (s * σ)
      rwa [← mul_assoc, show s * s = 1 from by simp [s, ← extendPerm0_mul], one_mul] at hback
    rw [signedPermState_def, signedPermState_def, map_smul, map_smul, ← hfock_eq, ← add_smul]
    have hsymm : (s * σ).symm 0 = σ.symm 0 := (Equiv.symm_apply_eq _).mpr (by simp [s])
    rw [permSignFactor_def, permSignFactor_def, hsymm, map_mul, show Equiv.Perm.sign s = -1 from
      by simp [s, Equiv.Perm.sign_swap hab], Units.val_mul, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_neg, Int.cast_one, show (-1 : ℝ) ^ ((σ.symm 0 : Fin (N + 1)) : ℕ) *
        (Equiv.Perm.sign σ : ℝ) + (-1 : ℝ) ^ ((σ.symm 0 : Fin (N + 1)) : ℕ) *
        (-1 * (Equiv.Perm.sign σ : ℝ)) = 0 by ring, zero_smul]
  rw [flavorSingletState_def, map_smul, map_sum]
  have hdouble : (2 : ℝ) • (∑ σ : Equiv.Perm (Fin (N + 1)),
      flavorRaiseLower b a (if σ i = 0 then signedPermState e id σ else 0)) = 0 := by
    rw [two_smul]
    conv_lhs => rhs; rw [(Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun _ ↦ rfl).symm]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have h0_iff : (s * σ) i = 0 ↔ σ i = 0 := by
      rw [Equiv.Perm.mul_apply]; rcases Fin.eq_zero_or_eq_succ (σ i) with h | ⟨m, h⟩ <;> simp [h, s]
    change flavorRaiseLower b a (if σ i = 0 then signedPermState e id σ else 0) +
      flavorRaiseLower b a (if (s * σ) i = 0 then signedPermState e id (s * σ) else 0) = 0
    by_cases hσ : σ i = 0
    · simp only [ite_eq_left hσ, ite_eq_left (h0_iff.mpr hσ), hpair σ]
    · simp only [ite_eq_right hσ, ite_eq_right (fun h ↦ hσ (h0_iff.mp h)), map_zero, add_zero]
  rw [(smul_eq_zero.mp hdouble).resolve_left (by norm_num), smul_zero]

private lemma flavorCounts_eq_one_of_no_zero (hcardV : Fintype.card V = N + 1)
    {S : Finset (V ×ₗ Fin N)} (hS : IsSingleHoleConfig S)
    (hk0 : (Finset.univ.filter (fun c : Fin N ↦ flavorCounts S c = 0)).card = 0) :
    flavorCounts S = fun _ : Fin N ↦ 1 := by
  have h1 := hS.2; have h2 := sum_flavorCounts S
  have hne0 (c : Fin N) : 1 ≤ flavorCounts S c := Nat.pos_of_ne_zero fun h ↦ by
    have hpos : 0 < (Finset.univ.filter (fun c : Fin N ↦ flavorCounts S c = 0)).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩⟩
    omega
  have hsum : ∑ _a : Fin N, (1 : ℕ) = ∑ a : Fin N, flavorCounts S a := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega
  exact funext fun c ↦ ((Finset.sum_eq_sum_iff_of_le fun a _ ↦ hne0 a).mp hsum c
    (Finset.mem_univ c)).symm

private lemma flavorSector_ground_state_step (hcardV : Fintype.card V = N + 1)
    (G : SimpleGraph V) (params : HubbardParams G) (e : Fin (N + 1) ≃o V)
    (hconn : SatisfiesConnectivityCondition G e) {A_sing : Fin (N + 1) → ℝ}
    (huniq_fb : ∀ ψ ∈ FlavorBalancedSubspace (V := V) (N := N),
      hubbardOp G params ψ = flavorBalancedGroundEnergy G params e • ψ →
      ∃ c : ℝ, ψ = c • ∑ i : Fin (N + 1), A_sing i • flavorSingletState e i)
    (k : ℕ) (n : Fin N → ℕ)
    (hex : ∃ S : Finset (V ×ₗ Fin N), IsSingleHoleConfig S ∧ flavorCounts S = n)
    (hk : (Finset.univ.filter (fun c : Fin N ↦ n c = 0)).card = k)
    {φ : FockSpace V N} (hφ : φ ∈ FlavorSectorSubspace n) :
    flavorBalancedGroundEnergy G params e * fockInner φ φ ≤ fockInner φ (hubbardOp G params φ) ∧
      (hubbardOp G params φ = flavorBalancedGroundEnergy G params e • φ →
        ∃ c : ℝ, φ = c • ∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) := by
  classical
  have hinner_rl (a b : Fin N) (x y : FockSpace V N) :
      fockInner (flavorRaiseLower a b x) y = fockInner x (flavorRaiseLower b a y) := by
    rw [flavorRaiseLower_apply, flavorRaiseLower_apply, fockInner_sum_left, fockInner_sum_right]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [fockInner_createOp, ← fockInner_symm, ← fockInner_createOp, fockInner_symm]
  induction k generalizing n φ with
  | zero =>
    obtain ⟨S, hS, hnS⟩ := hex; subst hnS; rw [flavorCounts_eq_one_of_no_zero hcardV hS hk] at hφ
    have hφ_fb : φ ∈ FlavorBalancedSubspace (V := V) (N := N) := by
      rw [flavorBalancedSubspace_def]
      have heq_set : {fockBasis S | (S : Finset (V ×ₗ Fin N))
            (_ : IsSingleHoleConfig S ∧ flavorCounts S = fun _ : Fin N ↦ 1)} =
          {fockBasis S | (S : Finset (V ×ₗ Fin N))
            (_ : IsSingleHoleConfig S ∧ IsFlavorBalancedConfig S)} := by
        ext x; constructor <;> rintro ⟨S, ⟨h1, h2⟩, rfl⟩
        · exact ⟨S, ⟨h1, (isFlavorBalancedConfig_iff (S := S)).mpr fun a ↦ congrFun h2 a⟩, rfl⟩
        · exact ⟨S, ⟨h1, funext fun a ↦ (isFlavorBalancedConfig_iff (S := S)).mp h2 a⟩, rfl⟩
      rw [← heq_set]; exact hφ
    refine ⟨?_, fun hHφ ↦ huniq_fb φ hφ_fb hHφ⟩
    rw [flavorBalancedSubspace_eq_span_signedPermState e,
      Submodule.mem_span_range_iff_exists_fun] at hφ_fb; obtain ⟨w, rfl⟩ := hφ_fb
    have hsum_in (f : Equiv.Perm (Fin (N + 1)) → ℝ) :
        fockInner (∑ σ, w σ • signedPermState e id σ) (∑ σ, f σ • signedPermState e id σ) =
          dotProduct w f := by
      rw [fockInner_sum_left]; simp_rw [fockInner_smul_left, fockInner_sum_right,
        fockInner_smul_right]; simp only [dotProduct]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp_rw [signedPermState_inner e σ]; rw [Finset.sum_eq_single σ] <;> simp_all [Ne.symm]
    rw [hsum_in w, hubbardOp_sum_signedPermState, hsum_in _]
    exact (existsUnique_flavorBalanced_ground_state G params e hconn).choose_spec.2.2.1 w
  | succ m ih =>
    obtain ⟨S, hS, hnS⟩ := hex; subst hnS
    have hne1 : flavorCounts S ≠ fun _ : Fin N ↦ 1 := fun h1 ↦ by
      have hemp : Finset.univ.filter (fun c : Fin N ↦ flavorCounts S c = 0) = ∅ := by
        ext c; simp [h1]
      rw [hemp, Finset.card_empty] at hk; omega
    obtain ⟨a, ha⟩ : ∃ a : Fin N, flavorCounts S a = 0 := by
      by_contra hall; push Not at hall; exact hne1 <| flavorCounts_eq_one_of_no_zero hcardV hS
        (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ ↦ hall c))
    obtain ⟨b, hb⟩ : ∃ b : Fin N, 2 ≤ flavorCounts S b := by
      have h1 := hS.2; have h2 := sum_flavorCounts S; by_contra hall; push Not at hall
      have hsp := Finset.add_sum_erase Finset.univ (fun c ↦ flavorCounts S c) (Finset.mem_univ a)
      have hle : ∑ c ∈ Finset.univ.erase a, flavorCounts S c ≤ (Finset.univ.erase a).card :=
        le_trans (Finset.sum_le_sum fun c _ ↦ show flavorCounts S c ≤ 1 by
          have := hall c; omega) (by simp)
      have hcard_er : (Finset.univ.erase a).card = N - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      have hN1 : 1 ≤ N := Fin.pos a; omega
    have hab : a ≠ b := fun h ↦ by subst h; omega
    let n' := Function.update (Function.update (flavorCounts S) a 1) b (flavorCounts S b - 1)
    let φ' := flavorRaiseLower a b φ
    obtain ⟨hφ'_mem, hraise⟩ := flavorRaiseLower_sector_step ha hb hφ
    have hkm' : (Finset.univ.filter (fun c : Fin N ↦ n' c = 0)).card = m := by
      rw [show Finset.univ.filter (fun c : Fin N ↦ n' c = 0) =
          (Finset.univ.filter (fun c : Fin N ↦ flavorCounts S c = 0)).erase a by
        ext c; simp only [n', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Function.update_apply]
        by_cases hcb : c = b; · subst hcb; simp [hab.symm]; omega
        · by_cases hca : c = a; · subst hca; simp [hab]
          · simp [hcb, hca],
        Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩), hk]; omega
    have hex_S' : ∃ S' : Finset (V ×ₗ Fin N), IsSingleHoleConfig S' ∧ flavorCounts S' = n' := by
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by dsimp only [flavorCounts] at hb; omega :
        0 < (S.filter (fun p ↦ (ofLex p).2 = b)).card)
      have hkb : modeIdx (ofLex p₀).1 b ∈ S := by
        rw [show modeIdx (ofLex p₀).1 b = p₀ from
          ofLex_inj.mp (Prod.ext rfl (Finset.mem_filter.mp hp₀).2.symm)]
        exact (Finset.mem_filter.mp hp₀).1
      exact ⟨_, isSingleHoleConfig_flavorCounts_insert_erase hab hS ha hkb⟩
    obtain ⟨ih_ray, ih_eig⟩ := ih n' hex_S' hkm' hφ'_mem
    have hnorm' : fockInner φ' φ' = (flavorCounts S b : ℝ) * fockInner φ φ := by
      rw [hinner_rl, hraise, fockInner_smul_right]
    have hcomm_apply : hubbardOp G params φ' = flavorRaiseLower a b (hubbardOp G params φ) :=
      (LinearMap.congr_fun (flavorRaiseLower_comp_hubbardOp G params a b) φ).symm
    have hquad' : fockInner φ' (hubbardOp G params φ') =
        (flavorCounts S b : ℝ) * fockInner φ (hubbardOp G params φ) := by
      obtain ⟨_, hraise_H⟩ :=
        flavorRaiseLower_sector_step ha hb (hubbardOp_mem_flavorSectorSubspace G params _ hφ)
      rw [hcomm_apply, hinner_rl, hraise_H, fockInner_smul_right]
    have hnb_pos : (0 : ℝ) < (flavorCounts S b : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨by rw [hnorm', hquad'] at ih_ray; nlinarith, fun hHφ ↦ ?_⟩
    obtain ⟨c, hc⟩ := ih_eig (by rw [hcomm_apply, hHφ, map_smul])
    have hφ_zero : (flavorCounts S b : ℝ) • φ = 0 := by
      rw [← hraise, hc, map_smul, show flavorRaiseLower b a
        (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) = 0 by
        simp only [map_sum, map_smul]; exact Finset.sum_eq_zero fun x _ ↦ by
          rw [flavorRaiseLower_flavorSingletState_eq_zero e x hab, smul_zero], smul_zero]
    exact ⟨0, by simp [(smul_eq_zero.mp hφ_zero).resolve_left hnb_pos.ne']⟩

/-- **Section II Main Lemma (, Eq. (10))**: for `N ≥ 2` and an
`(N + 1)`-site graph `G` satisfying `SatisfiesConnectivityCondition G e`, the single-hole ground
state of `hubbardOp G params` across the **entire** `SingleHoleSubspace` has energy
`E₀ = flavorBalancedGroundEnergy G params e` and is unique up to scaling, given by a strictly
positive linear combination `∑ i, A_sing i • flavorSingletState e i` (`0 < A_sing i`). -/
theorem subgraph_ground_state_flavor_singlet (hcardV : Fintype.card V = N + 1)
    (G : SimpleGraph V) (params : HubbardParams G) (e : Fin (N + 1) ≃o V)
    (hconn : SatisfiesConnectivityCondition G e) :
    ∃ A_sing : Fin (N + 1) → ℝ, (∀ i, 0 < A_sing i) ∧
      (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) ∈
        SingleHoleSubspace (V := V) (N := N) ∧
      hubbardOp G params (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) =
        flavorBalancedGroundEnergy G params e •
          (∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) ∧
      (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
        flavorBalancedGroundEnergy G params e * fockInner ψ ψ ≤
          fockInner ψ (hubbardOp G params ψ)) ∧
      (∀ ψ ∈ SingleHoleSubspace (V := V) (N := N),
        hubbardOp G params ψ = flavorBalancedGroundEnergy G params e • ψ →
        ∃ c : ℝ, ψ = c • ∑ i : Fin (N + 1), A_sing i • flavorSingletState e i) := by
  classical
  obtain ⟨A_sing, hA_sing_pos, hH_sing, huniq_fb⟩ :=
    flavorBalanced_ground_state_is_flavorSinglet G params e hconn
  let E₀ := flavorBalancedGroundEnergy G params e
  let Ψ_sing := ∑ i : Fin (N + 1), A_sing i • flavorSingletState e i
  have hΨ_sing_mem : Ψ_sing ∈ SingleHoleSubspace (V := V) (N := N) := Submodule.sum_mem _
    fun i _ ↦ Submodule.smul_mem _ _ (flavorSingletState_mem_singleHoleSubspace e i)
  have hex_S_of_ne_zero {n : Fin N → ℕ} {φ : FockSpace V N} (hφ : φ ∈ FlavorSectorSubspace n)
      (hφ0 : φ ≠ 0) : ∃ S : Finset (V ×ₗ Fin N), IsSingleHoleConfig S ∧ flavorCounts S = n := by
    by_contra hnone; apply hφ0
    exact span_mem_eq_zero LinearMap.id hφ fun S hS ↦ absurd ⟨S, hS⟩ hnone
  let S_sec := Finset.univ.image (flavorCounts (V := V) (N := N))
  have horth_sec {u v : (Fin N → ℕ) → FockSpace V N}
      (hu : ∀ n, u n ∈ FlavorSectorSubspace n) (hv : ∀ n, v n ∈ FlavorSectorSubspace n) :
      fockInner (∑ n ∈ S_sec, u n) (∑ n ∈ S_sec, v n) = ∑ n ∈ S_sec, fockInner (u n) (v n) := by
    rw [fockInner_sum_left]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [fockInner_sum_right, Finset.sum_eq_single n]
    · exact fun m _ hmn ↦ fockInner_eq_zero_of_flavorSectorSubspace hmn.symm (hu n) (hv m)
    · exact fun hnot ↦ absurd hn hnot
  refine ⟨A_sing, hA_sing_pos, hΨ_sing_mem, hH_sing, ?_, ?_⟩
  · intro ψ hψ; obtain ⟨ψ_sec, hψ_sec_mem, hψ_eq⟩ := exists_flavorSector_decomp hψ
    rw [show fockInner ψ ψ = ∑ n ∈ S_sec, fockInner (ψ_sec n) (ψ_sec n) by
        conv_lhs => rw [hψ_eq]; exact horth_sec hψ_sec_mem hψ_sec_mem,
      show fockInner ψ (hubbardOp G params ψ) =
          ∑ n ∈ S_sec, fockInner (ψ_sec n) (hubbardOp G params (ψ_sec n)) by
        conv_lhs => rw [hψ_eq, map_sum]
        exact horth_sec hψ_sec_mem
          fun m ↦ hubbardOp_mem_flavorSectorSubspace G params m (hψ_sec_mem m),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    by_cases hφ0 : ψ_sec n = 0; · simp [hφ0]
    · exact (flavorSector_ground_state_step hcardV G params e hconn huniq_fb _ n
        (hex_S_of_ne_zero (hψ_sec_mem n) hφ0) rfl (hψ_sec_mem n)).1
  · intro ψ hψ hHψ; obtain ⟨ψ_sec, hψ_sec_mem, hψ_eq⟩ := exists_flavorSector_decomp hψ
    have hdiff_sum : (∑ n ∈ S_sec, (hubbardOp G params (ψ_sec n) - E₀ • ψ_sec n)) = 0 := by
      simp only [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum]; rw [← hψ_eq, hHψ, sub_self]
    have hsec_eig (n : Fin N → ℕ) (hn : n ∈ S_sec) :
        hubbardOp G params (ψ_sec n) = E₀ • ψ_sec n := by
      have hdiff_mem (m : Fin N → ℕ) :
          hubbardOp G params (ψ_sec m) - E₀ • ψ_sec m ∈ FlavorSectorSubspace m :=
        Submodule.sub_mem _ (hubbardOp_mem_flavorSectorSubspace G params m (hψ_sec_mem m))
          (Submodule.smul_mem _ _ (hψ_sec_mem m))
      have hinner0 := congr_arg
        (fun χ ↦ fockInner (hubbardOp G params (ψ_sec n) - E₀ • ψ_sec n) χ) hdiff_sum
      rw [fockInner_sum_right, Finset.sum_eq_single n] at hinner0
      · rw [fockInner_zero_right, fockInner_self_eq_zero] at hinner0; exact sub_eq_zero.mp hinner0
      · exact fun m _ hmn ↦ fockInner_eq_zero_of_flavorSectorSubspace hmn.symm
          (hdiff_mem n) (hdiff_mem m)
      · exact fun hnot ↦ absurd hn hnot
    have hex_c (n : Fin N → ℕ) (hn : n ∈ S_sec) : ∃ c : ℝ, ψ_sec n = c • Ψ_sing := by
      by_cases hφ0 : ψ_sec n = 0; · exact ⟨0, by simp [hφ0]⟩
      · exact (flavorSector_ground_state_step hcardV G params e hconn huniq_fb _ n
          (hex_S_of_ne_zero (hψ_sec_mem n) hφ0) rfl (hψ_sec_mem n)).2 (hsec_eig n hn)
    choose c hc using hex_c; refine ⟨∑ n ∈ S_sec.attach, c n.1 n.2, ?_⟩
    rw [hψ_eq, ← Finset.sum_attach S_sec (fun n ↦ ψ_sec n), Finset.sum_smul]
    exact Finset.sum_congr rfl fun n _ ↦ hc n.1 n.2

end SUSymmetry

end Papers.arxiv_2307_09500
