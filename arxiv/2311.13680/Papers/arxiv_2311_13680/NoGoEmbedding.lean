module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Buican, Rajath Radhakrishnan,
   "Qudit Stabilizer Codes, CFTs, and Topological Surfaces", arXiv:2311.13680 (v1),
   https://arxiv.org/abs/2311.13680v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13680.CFTCodeMap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Appendix A No-Go Theorem, $E_2$ Sharpness, and Appendix C Non-Self-Dual Embeddings

Formalization of Appendix A (`Qudit_codes_and_CFTs_arXiv.tex`, lines 1828–1958, together with the
$r = 1$ sharpness embedding at $E_2$) and Appendix C (`Qudit_codes_and_CFTs_arXiv.tex`, lines
2034–2060) of Matthew Buican and Rajath Radhakrishnan, *Qudit Stabilizer Codes, CFTs, and
Topological Surfaces* (`arXiv:2311.13680v1`), proved from standard Lean axioms.

## Main declarations

- `e2rTrivialGauging`, `e2rTwistedGauging`, `e2rFamily`: the seven higher gaugings of
  $E_{2^r} = \mathrm{dyadicU}\, r$.
- `e2rGen₁`, `e2rGen₂`, `e2rGen₃`, `e2rGen₄`, `d₂` (`d₂_def`, `d₂_apply`): generators and
  two-qudit dimensions `2^r`.
- `no_lagrangian_map_e2r`, `no_universal_code_embedding_e2r`: for $r \ge 2$, no additive
  homomorphism `foldedBulk (dyadicU r) →+ AbelianPauli (d₂ r)` maps all seven orbifolds to
  Lagrangian Pauli subgroups.
- `e2FullEmbeddingEquiv`, `e2_lagrangian_exhaustive`, `e2_map_isSymplecticLagrangian`,
  `e2FullGraphEmbedding`: at $r = 1$, $E_2$ has six Lagrangians and embeds fully into
  `codeGraph (fun _ : Fin 2 ↦ 2)`.
- `sqDims`, `nonSelfDualCodeMap`, `isSymplecticIsotropic_nonSelfDualCodeSubgroup`,
  `exists_stabilizerSubgroup_nonSelfDualCode`, `finrank_codeSubspace_nonSelfDualCode`,
  `isotropicCodeGraph`, `nonSelfDualGraphEmbedding`: Appendix C Hadamard-scaled embedding of the
  full orbifold graph of any `MTCDecomposition` into `isotropicCodeGraph (sqDims β)`.
-/

public section

open TauCeti

namespace Papers.arxiv_2311_13680

private theorem dyadicU_quadratic_apply (r : ℕ) (x : FiniteQuadraticModule.dyadicU r) :
    (FiniteQuadraticModule.dyadicU r).quadratic x = ZMod.toRatAddCircle (2 ^ r) (x.1 * x.2) :=
  FiniteQuadraticModule.dyadicU_quadratic r x

private theorem dyadicU_pairing_apply (r : ℕ) (x y : FiniteQuadraticModule.dyadicU r) :
    (FiniteQuadraticModule.dyadicU r).toFiniteBilinearModule.pairing x y =
      ZMod.toRatAddCircle (2 ^ r) (x.1 * y.2 + y.1 * x.2) :=
  FiniteQuadraticModule.dyadicU_pairing r x y

private theorem char_zero_apply {M : Type*} [AddCommGroup M] (x : M) :
    (0 : CharacterModule M) x = 0 := rfl
private theorem char_add_apply {M : Type*} [AddCommGroup M] (c₁ c₂ : CharacterModule M) (x : M) :
    (c₁ + c₂) x = c₁ x + c₂ x := rfl
private theorem char_neg_apply {M : Type*} [AddCommGroup M] (c : CharacterModule M) (x : M) :
    (-c) x = -c x := rfl
private theorem char_nsmul_apply {M : Type*} [AddCommGroup M] (n : ℕ) (c : CharacterModule M)
    (x : M) : (n • c) x = n • c x := rfl

/-! ### 1. Appendix A: The 7 Orbifolds of $E_{2^r}$ and No-Go Theorem ($r \ge 2$) -/

theorem sMatrix_dyadicU (r : ℕ) (g h : FiniteQuadraticModule.dyadicU r) :
    sMatrix (FiniteQuadraticModule.dyadicU r) g h =
      expCircle (ZMod.toRatAddCircle (2 ^ r) (g.1 * h.2 + h.1 * g.2)) := by
  rw [sMatrix_apply, dyadicU_pairing_apply]

theorem topSpin_dyadicU (r : ℕ) (g : FiniteQuadraticModule.dyadicU r) :
    topSpin (FiniteQuadraticModule.dyadicU r) g =
      expCircle (ZMod.toRatAddCircle (2 ^ r) (g.1 * g.2)) := by
  rw [topSpin_apply, dyadicU_quadratic_apply]

/-- Trivial-torsion higher gauging `(Q, [1])` on $E_{2^r} = \mathrm{dyadicU}\, r$. -/
noncomputable def e2rTrivialGauging (r : ℕ) (Q : AddSubgroup (FiniteQuadraticModule.dyadicU r)) :
    HigherGauging (FiniteQuadraticModule.dyadicU r) where
  Q := Q
  ξ := AddMonoidHom.mk' (fun g ↦ AddMonoidHom.mk'
      (fun h ↦ ZMod.toRatAddCircle (2 ^ r) (h.1.1 * g.1.2)) fun h₁ h₂ ↦ by
        rw [← map_add]; congr 1
        change (h₁.1.1 + h₂.1.1) * g.1.2 = h₁.1.1 * g.1.2 + h₂.1.1 * g.1.2; ring)
    fun g₁ g₂ ↦ CharacterModule.ext _ fun h ↦ by
      change ZMod.toRatAddCircle (2 ^ r) (h.1.1 * (g₁.1.2 + g₂.1.2)) =
        ZMod.toRatAddCircle (2 ^ r) (h.1.1 * g₁.1.2) +
          ZMod.toRatAddCircle (2 ^ r) (h.1.1 * g₂.1.2)
      rw [← map_add]; congr 1; ring
  diag_eq g := by
    change ZMod.toRatAddCircle (2 ^ r) (g.1.1 * g.1.2) = _; rw [dyadicU_quadratic_apply]

@[simp] theorem e2rTrivialGauging_Q (r : ℕ) (Q : AddSubgroup (FiniteQuadraticModule.dyadicU r)) :
    (e2rTrivialGauging r Q).Q = Q := by rfl
@[simp] theorem e2rTrivialGauging_xi (r : ℕ) (Q : AddSubgroup (FiniteQuadraticModule.dyadicU r))
    (g h : (e2rTrivialGauging r Q).Q) :
    (e2rTrivialGauging r Q).ξ g h = ZMod.toRatAddCircle (2 ^ r) (h.1.1 * g.1.2) := by rfl

/-- Twisted-torsion higher gauging `(⊤, [σ])` on $E_{2^r}$ with `σ(g, h) = exp(2πi g₁ h₂ / 2^r)`.
-/
noncomputable def e2rTwistedGauging (r : ℕ) : HigherGauging (FiniteQuadraticModule.dyadicU r) where
  Q := ⊤
  ξ := AddMonoidHom.mk' (fun g ↦ AddMonoidHom.mk'
      (fun h ↦ ZMod.toRatAddCircle (2 ^ r) (2 * h.1.1 * g.1.2 - g.1.1 * h.1.2))
      fun h₁ h₂ ↦ by
        rw [← map_add]; congr 1
        change 2 * (h₁.1.1 + h₂.1.1) * g.1.2 - g.1.1 * (h₁.1.2 + h₂.1.2) = _; ring)
    fun g₁ g₂ ↦ CharacterModule.ext _ fun h ↦ by
      change ZMod.toRatAddCircle (2 ^ r)
          (2 * h.1.1 * (g₁.1.2 + g₂.1.2) - (g₁.1.1 + g₂.1.1) * h.1.2) =
        ZMod.toRatAddCircle (2 ^ r) (2 * h.1.1 * g₁.1.2 - g₁.1.1 * h.1.2) +
          ZMod.toRatAddCircle (2 ^ r) (2 * h.1.1 * g₂.1.2 - g₂.1.1 * h.1.2)
      rw [← map_add]; congr 1; ring
  diag_eq g := by
    change ZMod.toRatAddCircle (2 ^ r) (2 * g.1.1 * g.1.2 - g.1.1 * g.1.2) = _
    rw [dyadicU_quadratic_apply]; congr 1; ring

@[simp] theorem e2rTwistedGauging_Q (r : ℕ) : (e2rTwistedGauging r).Q = ⊤ := by rfl
@[simp] theorem e2rTwistedGauging_xi (r : ℕ) (g h : (e2rTwistedGauging r).Q) :
    (e2rTwistedGauging r).ξ g h =
      ZMod.toRatAddCircle (2 ^ r) (2 * h.1.1 * g.1.2 - g.1.1 * h.1.2) := by rfl

theorem mem_orbifoldSubgroup_e2rTrivialGauging_iff (r : ℕ)
    (Q : AddSubgroup (FiniteQuadraticModule.dyadicU r))
    (pq : foldedBulk (FiniteQuadraticModule.dyadicU r)) :
    pq ∈ orbifoldSubgroup (e2rTrivialGauging r Q) ↔
      pq.2 - pq.1 ∈ Q ∧
        ∀ h : FiniteQuadraticModule.dyadicU r, h ∈ Q → h.1 * pq.1.2 + pq.2.1 * h.2 = 0 := by
  rw [mem_orbifoldSubgroup_iff]
  refine ⟨fun ⟨hq, hsec⟩ ↦ ⟨hq, fun h hh ↦ ?_⟩, fun ⟨hq, hsec⟩ ↦ ⟨hq, ?_⟩⟩
  · have hp := (mem_orbifoldSector_iff_pairing _ _ _).mp hsec ⟨h, hh⟩
    rw [dyadicU_pairing_apply, e2rTrivialGauging_xi, ← map_add, ZMod.toRatAddCircle_eq_zero] at hp
    exact (by change h.1 * pq.1.2 + pq.1.1 * h.2 + (pq.2.1 - pq.1.1) * h.2 = _; ring :
      h.1 * pq.1.2 + pq.1.1 * h.2 + (pq.2 - pq.1).1 * h.2 = h.1 * pq.1.2 + pq.2.1 * h.2) ▸ hp
  · rw [mem_orbifoldSector_iff_pairing]; intro h
    rw [dyadicU_pairing_apply, e2rTrivialGauging_xi, ← map_add, ZMod.toRatAddCircle_eq_zero]
    exact (by change h.1.1 * pq.1.2 + pq.1.1 * h.1.2 + (pq.2.1 - pq.1.1) * h.1.2 = _; ring :
      h.1.1 * pq.1.2 + pq.1.1 * h.1.2 + (pq.2 - pq.1).1 * h.1.2 =
        h.1.1 * pq.1.2 + pq.2.1 * h.1.2).symm ▸ hsec h.1 h.2

theorem mem_orbifoldSubgroup_e2rTwistedGauging_iff (r : ℕ)
    (pq : foldedBulk (FiniteQuadraticModule.dyadicU r)) :
    pq ∈ orbifoldSubgroup (e2rTwistedGauging r) ↔
      pq.2.2 = 2 * pq.1.2 ∧ pq.1.1 = 2 * pq.2.1 := by
  rw [mem_orbifoldSubgroup_iff]
  refine ⟨fun ⟨_, hsec⟩ ↦ ?_, fun ⟨h2, h1⟩ ↦ ⟨trivial, ?_⟩⟩
  · have hsec' := (mem_orbifoldSector_iff_pairing _ _ _).mp hsec
    have h10 := hsec' ⟨(1, 0), trivial⟩; have h01 := hsec' ⟨(0, 1), trivial⟩
    rw [dyadicU_pairing_apply, e2rTwistedGauging_xi, ← map_add, ZMod.toRatAddCircle_eq_zero]
      at h10 h01
    change 1 * pq.1.2 + pq.1.1 * 0 + (2 * (pq.2.1 - pq.1.1) * 0 - 1 * (pq.2.2 - pq.1.2)) = 0
      at h10
    change 0 * pq.1.2 + pq.1.1 * 1 + (2 * (pq.2.1 - pq.1.1) * 1 - 0 * (pq.2.2 - pq.1.2)) = 0
      at h01
    exact ⟨by linear_combination -h10, by linear_combination -h01⟩
  · rw [mem_orbifoldSector_iff_pairing]; intro h
    rw [dyadicU_pairing_apply, e2rTwistedGauging_xi, ← map_add, ZMod.toRatAddCircle_eq_zero]
    change h.1.1 * pq.1.2 + pq.1.1 * h.1.2 +
        (2 * (pq.2.1 - pq.1.1) * h.1.2 - h.1.1 * (pq.2.2 - pq.1.2)) = 0
    rw [h2, h1]; ring

/-- The seven `HigherGauging` structures on $E_{2^r}$ used in Appendix A. -/
noncomputable def e2rFamily (r : ℕ) : Fin 7 → HigherGauging (FiniteQuadraticModule.dyadicU r)
  | 0 => e2rTrivialGauging r ⊥
  | 1 => e2rTrivialGauging r (AddSubgroup.zmultiples (0, 1))
  | 2 => e2rTrivialGauging r (AddSubgroup.zmultiples (1, 0))
  | 3 => e2rTrivialGauging r (AddSubgroup.closure {(0, (2 ^ (r - 1) : ZMod (2 ^ r))),
      ((2 ^ (r - 1) : ZMod (2 ^ r)), 0)})
  | 4 => e2rTrivialGauging r (AddSubgroup.zmultiples (1, -1))
  | 5 => e2rTrivialGauging r ⊤
  | 6 => e2rTwistedGauging r

theorem e2rFamily_def (r : ℕ) (i : Fin 7) :
    e2rFamily r i = match i with
      | 0 => e2rTrivialGauging r ⊥
      | 1 => e2rTrivialGauging r (AddSubgroup.zmultiples (0, 1))
      | 2 => e2rTrivialGauging r (AddSubgroup.zmultiples (1, 0))
      | 3 => e2rTrivialGauging r (AddSubgroup.closure {(0, (2 ^ (r - 1) : ZMod (2 ^ r))),
          ((2 ^ (r - 1) : ZMod (2 ^ r)), 0)})
      | 4 => e2rTrivialGauging r (AddSubgroup.zmultiples (1, -1))
      | 5 => e2rTrivialGauging r ⊤
      | 6 => e2rTwistedGauging r := by fin_cases i <;> rfl

@[simp] theorem e2rFamily_zero (r : ℕ) : e2rFamily r 0 = e2rTrivialGauging r ⊥ := by rfl
@[simp] theorem e2rFamily_one (r : ℕ) :
    e2rFamily r 1 = e2rTrivialGauging r (AddSubgroup.zmultiples (0, 1)) := by rfl
@[simp] theorem e2rFamily_two (r : ℕ) :
    e2rFamily r 2 = e2rTrivialGauging r (AddSubgroup.zmultiples (1, 0)) := by rfl
@[simp] theorem e2rFamily_three (r : ℕ) :
    e2rFamily r 3 = e2rTrivialGauging r (AddSubgroup.closure
      {(0, (2 ^ (r - 1) : ZMod (2 ^ r))), ((2 ^ (r - 1) : ZMod (2 ^ r)), 0)}) := by rfl
@[simp] theorem e2rFamily_four (r : ℕ) :
    e2rFamily r 4 = e2rTrivialGauging r (AddSubgroup.zmultiples (1, -1)) := by rfl
@[simp] theorem e2rFamily_five (r : ℕ) : e2rFamily r 5 = e2rTrivialGauging r ⊤ := by rfl
@[simp] theorem e2rFamily_six (r : ℕ) : e2rFamily r 6 = e2rTwistedGauging r := by rfl

theorem e2rFamily_zero_eq_cardy (r : ℕ) :
    e2rFamily r 0 = cardyGauging (FiniteQuadraticModule.dyadicU r) := by
  have hQ : (e2rFamily r 0).Q = (cardyGauging (FiniteQuadraticModule.dyadicU r)).Q :=
    (cardyGauging_Q _).symm
  refine HigherGauging.ext hQ fun g h hg hh ↦ ?_
  rcases AddSubgroup.mem_bot.mp hg with rfl
  rcases AddSubgroup.mem_bot.mp hh with rfl
  rw [show (⟨0, hg⟩ : (e2rFamily r 0).Q) = 0 from rfl, map_zero,
    show (⟨0, hQ ▸ hg⟩ : (cardyGauging (FiniteQuadraticModule.dyadicU r)).Q) = 0 from rfl,
    map_zero]

theorem e2rFamily_one_three_eq_five : e2rFamily 1 3 = e2rFamily 1 5 := by
  refine HigherGauging.ext ?_ fun _ _ _ _ ↦ rfl
  rw [e2rFamily_three, e2rFamily_five, e2rTrivialGauging_Q, e2rTrivialGauging_Q, eq_top_iff]
  rintro ⟨a, b⟩ _
  have h1 : ((2 ^ (1 - 1) : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1))) ∈ AddSubgroup.closure
      {(0, (2 ^ (1 - 1) : ZMod (2 ^ 1))), ((2 ^ (1 - 1) : ZMod (2 ^ 1)), 0)} :=
    AddSubgroup.subset_closure (by simp)
  have h2 : ((0 : ZMod (2 ^ 1)), (2 ^ (1 - 1) : ZMod (2 ^ 1))) ∈ AddSubgroup.closure
      {(0, (2 ^ (1 - 1) : ZMod (2 ^ 1))), ((2 ^ (1 - 1) : ZMod (2 ^ 1)), 0)} :=
    AddSubgroup.subset_closure (by simp)
  rw [show (a, b) = a.val • ((2 ^ (1 - 1) : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1))) +
      b.val • ((0 : ZMod (2 ^ 1)), (2 ^ (1 - 1) : ZMod (2 ^ 1))) from
    Prod.ext (by simp [nsmul_eq_mul]) (by simp [nsmul_eq_mul])]
  exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ h1 _) (AddSubgroup.nsmul_mem _ h2 _)

/-- Primary $\mathcal{O}_{(0,1),\overline{(0,1)}}$ in $E_{2^r} \times \overline{E_{2^r}}$. -/
def e2rGen₁ (r : ℕ) : foldedBulk (FiniteQuadraticModule.dyadicU r) := ((0, 1), (0, 1))
/-- Primary $\mathcal{O}_{(1,0),\overline{(1,0)}}$ in $E_{2^r} \times \overline{E_{2^r}}$. -/
def e2rGen₂ (r : ℕ) : foldedBulk (FiniteQuadraticModule.dyadicU r) := ((1, 0), (1, 0))
/-- Primary $\mathcal{O}_{(0,0),\overline{(0,1)}}$ in $E_{2^r} \times \overline{E_{2^r}}$. -/
def e2rGen₃ (r : ℕ) : foldedBulk (FiniteQuadraticModule.dyadicU r) := ((0, 0), (0, 1))
/-- Primary $\mathcal{O}_{(0,0),\overline{(1,0)}}$ in $E_{2^r} \times \overline{E_{2^r}}$. -/
def e2rGen₄ (r : ℕ) : foldedBulk (FiniteQuadraticModule.dyadicU r) := ((0, 0), (1, 0))

@[simp] theorem e2rGen₁_fst (r : ℕ) : (e2rGen₁ r).1 = (0, 1) := by rfl
@[simp] theorem e2rGen₁_snd (r : ℕ) : (e2rGen₁ r).2 = (0, 1) := by rfl
@[simp] theorem e2rGen₂_fst (r : ℕ) : (e2rGen₂ r).1 = (1, 0) := by rfl
@[simp] theorem e2rGen₂_snd (r : ℕ) : (e2rGen₂ r).2 = (1, 0) := by rfl
@[simp] theorem e2rGen₃_fst (r : ℕ) : (e2rGen₃ r).1 = (0, 0) := by rfl
@[simp] theorem e2rGen₃_snd (r : ℕ) : (e2rGen₃ r).2 = (0, 1) := by rfl
@[simp] theorem e2rGen₄_fst (r : ℕ) : (e2rGen₄ r).1 = (0, 0) := by rfl
@[simp] theorem e2rGen₄_snd (r : ℕ) : (e2rGen₄ r).2 = (1, 0) := by rfl

theorem mem_orbifoldSubgroup_e2rFamily_zero_iff (r : ℕ)
    (pq : foldedBulk (FiniteQuadraticModule.dyadicU r)) :
    pq ∈ orbifoldSubgroup (e2rFamily r 0) ↔ pq.1 = pq.2 := by
  rw [e2rFamily_zero_eq_cardy, mem_orbifoldSubgroup_cardyGauging_iff]

theorem mem_orbifoldSubgroup_e2rFamily_one_iff (r : ℕ)
    (pq : foldedBulk (FiniteQuadraticModule.dyadicU r)) :
    pq ∈ orbifoldSubgroup (e2rFamily r 1) ↔ pq.1.1 = 0 ∧ pq.2.1 = 0 := by
  rw [e2rFamily_one, mem_orbifoldSubgroup_e2rTrivialGauging_iff]
  refine ⟨fun ⟨hq, hsec⟩ ↦ ?_, fun ⟨hp1, hq1⟩ ↦ ⟨?_, fun h hh ↦ ?_⟩⟩
  · have hq0 := hsec ((0, 1) : FiniteQuadraticModule.dyadicU r) (AddSubgroup.mem_zmultiples _)
    simp only [zero_mul, zero_add, mul_one] at hq0
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    have hk1 := congrArg Prod.fst hk
    change k • (0 : ZMod (2 ^ r)) = pq.2.1 - pq.1.1 at hk1; rw [smul_zero] at hk1
    exact ⟨by linear_combination hk1 + hq0, hq0⟩
  · refine AddSubgroup.mem_zmultiples_iff.mpr ⟨((pq.2.2 - pq.1.2).val : ℤ), Prod.ext ?_ ?_⟩
    · change ((pq.2.2 - pq.1.2).val : ℤ) • (0 : ZMod (2 ^ r)) = pq.2.1 - pq.1.1; simp [hp1, hq1]
    · change ((pq.2.2 - pq.1.2).val : ℤ) • (1 : ZMod (2 ^ r)) = pq.2.2 - pq.1.2; simp
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
    change (k • (0 : ZMod (2 ^ r))) * pq.1.2 + pq.2.1 * (k • (1 : ZMod (2 ^ r))) = 0; simp [hq1]

theorem mem_orbifoldSubgroup_e2rFamily_two_iff (r : ℕ)
    (pq : foldedBulk (FiniteQuadraticModule.dyadicU r)) :
    pq ∈ orbifoldSubgroup (e2rFamily r 2) ↔ pq.1.2 = 0 ∧ pq.2.2 = 0 := by
  rw [e2rFamily_two, mem_orbifoldSubgroup_e2rTrivialGauging_iff]
  refine ⟨fun ⟨hq, hsec⟩ ↦ ?_, fun ⟨hp2, hq2⟩ ↦ ⟨?_, fun h hh ↦ ?_⟩⟩
  · have hp0 := hsec ((1, 0) : FiniteQuadraticModule.dyadicU r) (AddSubgroup.mem_zmultiples _)
    simp only [one_mul, mul_zero, add_zero] at hp0
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    have hk2 := congrArg Prod.snd hk
    change k • (0 : ZMod (2 ^ r)) = pq.2.2 - pq.1.2 at hk2; rw [smul_zero] at hk2
    exact ⟨hp0, by linear_combination -hk2 + hp0⟩
  · refine AddSubgroup.mem_zmultiples_iff.mpr ⟨((pq.2.1 - pq.1.1).val : ℤ), Prod.ext ?_ ?_⟩
    · change ((pq.2.1 - pq.1.1).val : ℤ) • (1 : ZMod (2 ^ r)) = pq.2.1 - pq.1.1; simp
    · change ((pq.2.1 - pq.1.1).val : ℤ) • (0 : ZMod (2 ^ r)) = pq.2.2 - pq.1.2; simp [hp2, hq2]
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
    change (k • (1 : ZMod (2 ^ r))) * pq.1.2 + pq.2.1 * (k • (0 : ZMod (2 ^ r))) = 0; simp [hp2]

theorem mem_orbifoldSubgroup_e2rFamily_four_iff (r : ℕ)
    (pq : foldedBulk (FiniteQuadraticModule.dyadicU r)) :
    pq ∈ orbifoldSubgroup (e2rFamily r 4) ↔ pq.1.1 = pq.2.2 ∧ pq.1.2 = pq.2.1 := by
  rw [e2rFamily_four, mem_orbifoldSubgroup_e2rTrivialGauging_iff]
  refine ⟨fun ⟨hq, hsec⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨?_, fun h hh ↦ ?_⟩⟩
  · have h0 := hsec ((1, -1) : FiniteQuadraticModule.dyadicU r) (AddSubgroup.mem_zmultiples _)
    simp only [one_mul, mul_neg, mul_one] at h0
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    have hk1 := congrArg Prod.fst hk; change k • (1 : ZMod (2 ^ r)) = pq.2.1 - pq.1.1 at hk1
    have hk2 := congrArg Prod.snd hk; change k • (-1 : ZMod (2 ^ r)) = pq.2.2 - pq.1.2 at hk2
    have hsum : pq.2.1 - pq.1.1 + (pq.2.2 - pq.1.2) = 0 := by
      rw [← hk1, ← hk2, smul_neg, add_neg_cancel]
    exact ⟨by linear_combination -hsum - h0, eq_of_sub_eq_zero (by linear_combination h0)⟩
  · refine AddSubgroup.mem_zmultiples_iff.mpr ⟨((pq.2.1 - pq.1.1).val : ℤ), Prod.ext ?_ ?_⟩
    · change ((pq.2.1 - pq.1.1).val : ℤ) • (1 : ZMod (2 ^ r)) = pq.2.1 - pq.1.1; simp
    · change ((pq.2.1 - pq.1.1).val : ℤ) • (-1 : ZMod (2 ^ r)) = pq.2.2 - pq.1.2
      simp [← h1, ← h2]
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
    change (k • (1 : ZMod (2 ^ r))) * pq.1.2 + pq.2.1 * (k • (-1 : ZMod (2 ^ r))) = 0
    simp [h2, mul_comm]

theorem mem_orbifoldSubgroup_e2rFamily_five_iff (r : ℕ)
    (pq : foldedBulk (FiniteQuadraticModule.dyadicU r)) :
    pq ∈ orbifoldSubgroup (e2rFamily r 5) ↔ pq.1.2 = 0 ∧ pq.2.1 = 0 := by
  rw [e2rFamily_five, mem_orbifoldSubgroup_e2rTrivialGauging_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨?_, ?_⟩, fun ⟨hp2, hq1⟩ ↦ ⟨trivial, fun h _ ↦ by simp [hp2, hq1]⟩⟩
  · simpa using h (1, 0) trivial
  · simpa using h (0, 1) trivial

theorem mem_orbifoldSubgroup_e2rFamily_six_iff (r : ℕ)
    (pq : foldedBulk (FiniteQuadraticModule.dyadicU r)) :
    pq ∈ orbifoldSubgroup (e2rFamily r 6) ↔ pq.2.2 = 2 * pq.1.2 ∧ pq.1.1 = 2 * pq.2.1 :=
  mem_orbifoldSubgroup_e2rTwistedGauging_iff r pq

private theorem zmod_pow_mul_eq_zero_iff {r : ℕ} (hr : 1 ≤ r) (x : ZMod (2 ^ r)) :
    (2 ^ (r - 1) : ZMod (2 ^ r)) * x = 0 ↔ Even x.val := by
  have hcast : (2 ^ (r - 1) : ZMod (2 ^ r)) * x = ((2 ^ (r - 1) * x.val : ℕ) : ZMod (2 ^ r)) := by
    push_cast; simp
  rw [hcast, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]; symm
  rw [← Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 2) (r - 1)), mul_comm _ 2,
    ← pow_succ', show r - 1 + 1 = r by omega]

private theorem zmod_two_mul_eq_zero_iff {r : ℕ} (hr : 1 ≤ r) (x : ZMod (2 ^ r)) :
    (2 : ZMod (2 ^ r)) * x = 0 ↔ 2 ^ (r - 1) ∣ x.val := by
  have hcast : (2 : ZMod (2 ^ r)) * x = ((2 * x.val : ℕ) : ZMod (2 ^ r)) := by push_cast; simp
  rw [hcast, ZMod.natCast_eq_zero_iff]; symm
  rw [← Nat.mul_dvd_mul_iff_left (by decide : 0 < 2), ← pow_succ', show r - 1 + 1 = r by omega]

private theorem mem_Q4_iff {r : ℕ} (hr : 1 ≤ r) (g : FiniteQuadraticModule.dyadicU r) :
    g ∈ AddSubgroup.closure {(0, (2 ^ (r - 1) : ZMod (2 ^ r))),
        ((2 ^ (r - 1) : ZMod (2 ^ r)), 0)} ↔
      2 ^ (r - 1) ∣ g.1.val ∧ 2 ^ (r - 1) ∣ g.2.val := by
  constructor
  · intro hg
    have hk' : (2 : ZMod (2 ^ r)) * (2 ^ (r - 1) : ZMod (2 ^ r)) = 0 := by
      have hk : ((2 * 2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, ← pow_succ']; exact dvd_of_eq (congrArg (2 ^ ·) (by omega))
      push_cast at hk; exact_mod_cast hk
    have h2 : (2 : ZMod (2 ^ r)) * g.1 = 0 ∧ (2 : ZMod (2 ^ r)) * g.2 = 0 := by
      induction hg using AddSubgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact ⟨mul_zero _, hk'⟩
        · exact ⟨hk', mul_zero _⟩
      | zero => exact ⟨mul_zero _, mul_zero _⟩
      | add x y _ _ ihx ihy =>
        change (2 : ZMod (2 ^ r)) * (x.1 + y.1) = 0 ∧ (2 : ZMod (2 ^ r)) * (x.2 + y.2) = 0
        simp [mul_add, ihx, ihy]
      | neg x _ ih =>
        change (2 : ZMod (2 ^ r)) * (-x.1) = 0 ∧ (2 : ZMod (2 ^ r)) * (-x.2) = 0
        simp [mul_neg, ih]
    exact ⟨(zmod_two_mul_eq_zero_iff hr g.1).mp h2.1, (zmod_two_mul_eq_zero_iff hr g.2).mp h2.2⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have ha' : g.1 = a • (2 ^ (r - 1) : ZMod (2 ^ r)) := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val g.1, ha]; push_cast; ring
    have hb' : g.2 = b • (2 ^ (r - 1) : ZMod (2 ^ r)) := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val g.2, hb]; push_cast; ring
    have h1 : (((2 ^ (r - 1) : ZMod (2 ^ r)), 0) : FiniteQuadraticModule.dyadicU r) ∈
        AddSubgroup.closure {(0, (2 ^ (r - 1) : ZMod (2 ^ r))),
          ((2 ^ (r - 1) : ZMod (2 ^ r)), 0)} :=
      AddSubgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have h2 : ((0, (2 ^ (r - 1) : ZMod (2 ^ r))) : FiniteQuadraticModule.dyadicU r) ∈
        AddSubgroup.closure {(0, (2 ^ (r - 1) : ZMod (2 ^ r))),
          ((2 ^ (r - 1) : ZMod (2 ^ r)), 0)} :=
      AddSubgroup.subset_closure (Set.mem_insert _ _)
    have hg_eq : g =
        a • (((2 ^ (r - 1) : ZMod (2 ^ r)), 0) : FiniteQuadraticModule.dyadicU r) +
          b • ((0, (2 ^ (r - 1) : ZMod (2 ^ r))) : FiniteQuadraticModule.dyadicU r) :=
      Prod.ext (by change g.1 = a • (2 ^ (r - 1) : ZMod (2 ^ r)) + b • 0; simpa using ha')
        (by change g.2 = a • 0 + b • (2 ^ (r - 1) : ZMod (2 ^ r)); simpa using hb')
    rw [hg_eq]
    exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ h1 _) (AddSubgroup.nsmul_mem _ h2 _)

theorem mem_orbifoldSubgroup_e2rFamily_three_iff {r : ℕ} (hr : 2 ≤ r)
    (pq : foldedBulk (FiniteQuadraticModule.dyadicU r)) :
    pq ∈ orbifoldSubgroup (e2rFamily r 3) ↔
      Even pq.1.1.val ∧ Even pq.1.2.val ∧
        2 ^ (r - 1) ∣ (pq.2.1 - pq.1.1).val ∧ 2 ^ (r - 1) ∣ (pq.2.2 - pq.1.2).val := by
  have hr1 : 1 ≤ r := by omega
  let p₁ : ZMod (2 ^ r) := pq.1.1; let p₂ : ZMod (2 ^ r) := pq.1.2; let q₁ : ZMod (2 ^ r) := pq.2.1
  have hmul_sub : ∀ d : ℕ, (q₁ - p₁).val = 2 ^ (r - 1) * d →
      (2 ^ (r - 1) : ZMod (2 ^ r)) * (q₁ - p₁) = 0 := fun d hd ↦ by
    have hcast : (2 ^ (r - 1) : ZMod (2 ^ r)) * (q₁ - p₁) =
        ((2 ^ (r - 1) * (2 ^ (r - 1) * d) : ℕ) : ZMod (2 ^ r)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (q₁ - p₁), hd]
      push_cast; rfl
    rw [hcast, ZMod.natCast_eq_zero_iff, ← mul_assoc, ← pow_add]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) d
  rw [e2rFamily_three, mem_orbifoldSubgroup_e2rTrivialGauging_iff]
  refine ⟨fun ⟨hq, hsec⟩ ↦ ?_, fun ⟨hp1, hp2, hd1, hd2⟩ ↦ ?_⟩
  · obtain ⟨hd1, hd2⟩ := (mem_Q4_iff hr1 (pq.2 - pq.1)).mp hq
    have hp2' := hsec (((2 ^ (r - 1) : ZMod (2 ^ r)), 0) : FiniteQuadraticModule.dyadicU r)
      (AddSubgroup.subset_closure (Or.inr rfl))
    have hq1' := hsec ((0, (2 ^ (r - 1) : ZMod (2 ^ r))) : FiniteQuadraticModule.dyadicU r)
      (AddSubgroup.subset_closure (Or.inl rfl))
    simp only [mul_zero, add_zero, zero_mul, zero_add] at hp2' hq1'
    obtain ⟨c, hc⟩ := hd1
    have hp1 : Even p₁.val := (zmod_pow_mul_eq_zero_iff hr1 p₁).mp (by
      have hq1'' : (2 ^ (r - 1) : ZMod (2 ^ r)) * q₁ = 0 := (mul_comm _ _).trans hq1'
      linear_combination hq1'' - hmul_sub c hc)
    exact ⟨hp1, (zmod_pow_mul_eq_zero_iff hr1 p₂).mp hp2', ⟨c, hc⟩, hd2⟩
  · refine ⟨(mem_Q4_iff hr1 (pq.2 - pq.1)).mpr ⟨hd1, hd2⟩, fun h hh ↦ ?_⟩
    obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := (mem_Q4_iff hr1 h).mp hh
    obtain ⟨d₁, hd₁⟩ := hd1
    have hp2_mul := (zmod_pow_mul_eq_zero_iff hr1 p₂).mpr hp2
    have hq1_mul : (2 ^ (r - 1) : ZMod (2 ^ r)) * q₁ = 0 := by
      linear_combination hmul_sub d₁ hd₁ + (zmod_pow_mul_eq_zero_iff hr1 p₁).mpr hp1
    have h1 : h.1 * p₂ = 0 := by
      rw [← ZMod.natCast_zmod_val h.1, hc₁]; push_cast
      rw [mul_comm (2 ^ (r - 1) : ZMod (2 ^ r)) _, mul_assoc, hp2_mul, mul_zero]
    have h2 : q₁ * h.2 = 0 := by
      rw [← ZMod.natCast_zmod_val h.2, hc₂]; push_cast
      rw [← mul_assoc, mul_comm q₁ _, hq1_mul, zero_mul]
    change h.1 * p₂ + q₁ * h.2 = 0; rw [h1, h2, add_zero]

theorem e2rGen₁_mem_e2rFamily_zero (r : ℕ) : e2rGen₁ r ∈ orbifoldSubgroup (e2rFamily r 0) :=
  (mem_orbifoldSubgroup_e2rFamily_zero_iff r _).mpr rfl
theorem e2rGen₂_mem_e2rFamily_zero (r : ℕ) : e2rGen₂ r ∈ orbifoldSubgroup (e2rFamily r 0) :=
  (mem_orbifoldSubgroup_e2rFamily_zero_iff r _).mpr rfl
theorem e2rGen₁_mem_e2rFamily_one (r : ℕ) : e2rGen₁ r ∈ orbifoldSubgroup (e2rFamily r 1) :=
  (mem_orbifoldSubgroup_e2rFamily_one_iff r _).mpr ⟨rfl, rfl⟩
theorem e2rGen₃_mem_e2rFamily_one (r : ℕ) : e2rGen₃ r ∈ orbifoldSubgroup (e2rFamily r 1) :=
  (mem_orbifoldSubgroup_e2rFamily_one_iff r _).mpr ⟨rfl, rfl⟩
theorem e2rGen₂_mem_e2rFamily_two (r : ℕ) : e2rGen₂ r ∈ orbifoldSubgroup (e2rFamily r 2) :=
  (mem_orbifoldSubgroup_e2rFamily_two_iff r _).mpr ⟨rfl, rfl⟩
theorem e2rGen₄_mem_e2rFamily_two (r : ℕ) : e2rGen₄ r ∈ orbifoldSubgroup (e2rFamily r 2) :=
  (mem_orbifoldSubgroup_e2rFamily_two_iff r _).mpr ⟨rfl, rfl⟩

theorem nsmul_two_e2rGen₁_mem_e2rFamily_three {r : ℕ} (hr : 2 ≤ r) :
    2 • e2rGen₁ r ∈ orbifoldSubgroup (e2rFamily r 3) := by
  rw [mem_orbifoldSubgroup_e2rFamily_three_iff hr]
  have h2val : ((2 : ZMod (2 ^ r)).val) = 2 := ZMod.val_natCast_of_lt
    (lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hr))
  refine ⟨⟨0, by change (2 • (0 : ZMod (2 ^ r))).val = _; simp⟩, ⟨1, ?_⟩,
    ⟨0, by change (2 • (0 : ZMod (2 ^ r)) - 2 • (0 : ZMod (2 ^ r))).val = _; simp⟩,
    ⟨0, by change (2 • (1 : ZMod (2 ^ r)) - 2 • (1 : ZMod (2 ^ r))).val = _; simp⟩⟩
  change ((2 • (1 : ZMod (2 ^ r))).val) = 1 + 1; simp [h2val]

theorem nsmul_two_e2rGen₂_mem_e2rFamily_three {r : ℕ} (hr : 2 ≤ r) :
    2 • e2rGen₂ r ∈ orbifoldSubgroup (e2rFamily r 3) := by
  rw [mem_orbifoldSubgroup_e2rFamily_three_iff hr]
  have h2val : ((2 : ZMod (2 ^ r)).val) = 2 := ZMod.val_natCast_of_lt
    (lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide : 0 < 2) hr))
  refine ⟨⟨1, ?_⟩, ⟨0, by change (2 • (0 : ZMod (2 ^ r))).val = _; simp⟩,
    ⟨0, by change (2 • (1 : ZMod (2 ^ r)) - 2 • (1 : ZMod (2 ^ r))).val = _; simp⟩,
    ⟨0, by change (2 • (0 : ZMod (2 ^ r)) - 2 • (0 : ZMod (2 ^ r))).val = _; simp⟩⟩
  change ((2 • (1 : ZMod (2 ^ r))).val) = 1 + 1; simp [h2val]

theorem nsmul_pow_e2rGen₃_mem_e2rFamily_three {r : ℕ} (hr : 2 ≤ r) :
    2 ^ (r - 1) • e2rGen₃ r ∈ orbifoldSubgroup (e2rFamily r 3) := by
  rw [mem_orbifoldSubgroup_e2rFamily_three_iff hr]
  refine ⟨⟨0, by change (2 ^ (r - 1) • (0 : ZMod (2 ^ r))).val = _; simp⟩,
    ⟨0, by change (2 ^ (r - 1) • (0 : ZMod (2 ^ r))).val = _; simp⟩,
    ⟨0, by change (2 ^ (r - 1) • (0 : ZMod (2 ^ r)) - 2 ^ (r - 1) • (0 : ZMod _)).val = _; simp⟩,
    ⟨1, ?_⟩⟩
  change (2 ^ (r - 1) • (1 : ZMod (2 ^ r)) - 2 ^ (r - 1) • (0 : ZMod (2 ^ r))).val = 2 ^ (r - 1) * 1
  rw [smul_zero, sub_zero, nsmul_eq_mul, mul_one,
    ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), mul_one]

theorem nsmul_pow_e2rGen₄_mem_e2rFamily_three {r : ℕ} (hr : 2 ≤ r) :
    2 ^ (r - 1) • e2rGen₄ r ∈ orbifoldSubgroup (e2rFamily r 3) := by
  rw [mem_orbifoldSubgroup_e2rFamily_three_iff hr]
  refine ⟨⟨0, by change (2 ^ (r - 1) • (0 : ZMod (2 ^ r))).val = _; simp⟩,
    ⟨0, by change (2 ^ (r - 1) • (0 : ZMod (2 ^ r))).val = _; simp⟩, ⟨1, ?_⟩,
    ⟨0, by change (2 ^ (r - 1) • (0 : ZMod (2 ^ r)) - 2 ^ (r - 1) • (0 : ZMod _)).val = _; simp⟩⟩
  change (2 ^ (r - 1) • (1 : ZMod (2 ^ r)) - 2 ^ (r - 1) • (0 : ZMod (2 ^ r))).val = 2 ^ (r - 1) * 1
  rw [smul_zero, sub_zero, nsmul_eq_mul, mul_one,
    ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), mul_one]

theorem orbifoldSubgroup_e2rFamily_three_eq_closure {r : ℕ} (hr : 2 ≤ r) :
    orbifoldSubgroup (e2rFamily r 3) =
      AddSubgroup.closure {2 • e2rGen₁ r, 2 • e2rGen₂ r,
        2 ^ (r - 1) • e2rGen₃ r, 2 ^ (r - 1) • e2rGen₄ r} := by
  apply le_antisymm
  · intro pq hpq
    rw [mem_orbifoldSubgroup_e2rFamily_three_iff hr] at hpq
    obtain ⟨hp1, hp2, ⟨b₁, hb₁⟩, ⟨b₂, hb₂⟩⟩ := hpq
    obtain ⟨a₁, ha₁⟩ := even_iff_two_dvd.mp hp1; obtain ⟨a₂, ha₂⟩ := even_iff_two_dvd.mp hp2
    have hp1_eq : pq.1.1 = a₁ • (2 : ZMod (2 ^ r)) := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val pq.1.1, ha₁]; push_cast; ring
    have hp2_eq : pq.1.2 = a₂ • (2 : ZMod (2 ^ r)) := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val pq.1.2, ha₂]; push_cast; ring
    have hd1_eq : pq.2.1 - pq.1.1 = b₁ • ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (pq.2.1 - pq.1.1), hb₁]; push_cast; ring
    have hd2_eq : pq.2.2 - pq.1.2 = b₂ • ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) := by
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val (pq.2.2 - pq.1.2), hb₂]; push_cast; ring
    have heq : pq = a₂ • (2 • e2rGen₁ r) + a₁ • (2 • e2rGen₂ r) +
        b₂ • (2 ^ (r - 1) • e2rGen₃ r) + b₁ • (2 ^ (r - 1) • e2rGen₄ r) := by
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
      · change pq.1.1 = a₂ • (2 • 0) + a₁ • (2 • 1) + b₂ • (2 ^ (r - 1) • 0) +
          b₁ • (2 ^ (r - 1) • 0); simpa [smul_smul] using hp1_eq
      · change pq.1.2 = a₂ • (2 • 1) + a₁ • (2 • 0) + b₂ • (2 ^ (r - 1) • 0) +
          b₁ • (2 ^ (r - 1) • 0); simpa [smul_smul] using hp2_eq
      · change pq.2.1 = a₂ • (2 • 0) + a₁ • (2 • 1) + b₂ • (2 ^ (r - 1) • 0) +
          b₁ • (2 ^ (r - 1) • 1)
        simp only [smul_zero, add_zero, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
          Nat.cast_pow] at hd1_eq hp1_eq ⊢; linear_combination hd1_eq + hp1_eq
      · change pq.2.2 = a₂ • (2 • 1) + a₁ • (2 • 0) + b₂ • (2 ^ (r - 1) • 1) +
          b₁ • (2 ^ (r - 1) • 0)
        simp only [smul_zero, add_zero, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
          Nat.cast_pow] at hd2_eq hp2_eq ⊢; linear_combination hd2_eq + hp2_eq
    rw [heq]
    refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _
  · rw [AddSubgroup.closure_le]; rintro x (rfl | rfl | rfl | rfl)
    exacts [nsmul_two_e2rGen₁_mem_e2rFamily_three hr, nsmul_two_e2rGen₂_mem_e2rFamily_three hr,
      nsmul_pow_e2rGen₃_mem_e2rFamily_three hr, nsmul_pow_e2rGen₄_mem_e2rFamily_three hr]

theorem nsmul_pow_eq_zero_of_mem_e2rFamily_three {r : ℕ} (hr : 2 ≤ r)
    {x : foldedBulk (FiniteQuadraticModule.dyadicU r)}
    (hx : x ∈ orbifoldSubgroup (e2rFamily r 3)) : 2 ^ (r - 1) • x = 0 := by
  have hr1 : 1 ≤ r := by omega
  obtain ⟨hp1, hp2, hd1, hd2⟩ := (mem_orbifoldSubgroup_e2rFamily_three_iff hr _).mp hx
  obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : r - 1 ≠ 0)
  have hp1_mul : ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) * x.1.1 = 0 := by
    push_cast; exact (zmod_pow_mul_eq_zero_iff hr1 x.1.1).mpr hp1
  have hp2_mul : ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) * x.1.2 = 0 := by
    push_cast; exact (zmod_pow_mul_eq_zero_iff hr1 x.1.2).mpr hp2
  have hd1_mul := (zmod_two_mul_eq_zero_iff hr1 _).mpr hd1
  have hd2_mul := (zmod_two_mul_eq_zero_iff hr1 _).mpr hd2
  have hk_cast : ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) = (k : ZMod (2 ^ r)) * 2 := by
    rw [hk]; push_cast; ring
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change 2 ^ (r - 1) • x.1.1 = 0; rw [nsmul_eq_mul]; exact hp1_mul
  · change 2 ^ (r - 1) • x.1.2 = 0; rw [nsmul_eq_mul]; exact hp2_mul
  · change 2 ^ (r - 1) • x.2.1 = 0; rw [nsmul_eq_mul]
    calc ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) * x.2.1 = (k : ZMod (2 ^ r)) * (2 * (x.2.1 - x.1.1)) +
          ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) * x.1.1 := by rw [hk_cast]; ring
      _ = 0 := by rw [hd1_mul, mul_zero, zero_add, hp1_mul]
  · change 2 ^ (r - 1) • x.2.2 = 0; rw [nsmul_eq_mul]
    calc ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) * x.2.2 = (k : ZMod (2 ^ r)) * (2 * (x.2.2 - x.1.2)) +
          ((2 ^ (r - 1) : ℕ) : ZMod (2 ^ r)) * x.1.2 := by rw [hk_cast]; ring
      _ = 0 := by rw [hd2_mul, mul_zero, zero_add, hp2_mul]

theorem e2rGen₁_add_e2rGen₂_mem_e2rFamily_four (r : ℕ) :
    e2rGen₁ r + e2rGen₂ r ∈ orbifoldSubgroup (e2rFamily r 4) := by
  rw [mem_orbifoldSubgroup_e2rFamily_four_iff]
  exact ⟨by change (0 : ZMod (2 ^ r)) + 1 = 1 + 0; ring,
    by change (1 : ZMod (2 ^ r)) + 0 = 0 + 1; ring⟩

theorem e2rGen₁_sub_e2rGen₃_add_e2rGen₄_mem_e2rFamily_four (r : ℕ) :
    e2rGen₁ r - e2rGen₃ r + e2rGen₄ r ∈ orbifoldSubgroup (e2rFamily r 4) := by
  rw [mem_orbifoldSubgroup_e2rFamily_four_iff]
  exact ⟨by change (0 : ZMod (2 ^ r)) - 0 + 0 = 1 - 1 + 0; ring,
    by change (1 : ZMod (2 ^ r)) - 0 + 0 = 0 - 0 + 1; ring⟩

theorem e2rGen₃_mem_e2rFamily_five (r : ℕ) : e2rGen₃ r ∈ orbifoldSubgroup (e2rFamily r 5) :=
  (mem_orbifoldSubgroup_e2rFamily_five_iff r _).mpr ⟨rfl, rfl⟩

theorem e2rGen₂_sub_e2rGen₄_mem_e2rFamily_five (r : ℕ) :
    e2rGen₂ r - e2rGen₄ r ∈ orbifoldSubgroup (e2rFamily r 5) := by
  rw [mem_orbifoldSubgroup_e2rFamily_five_iff]
  exact ⟨by change (0 : ZMod (2 ^ r)) - 0 = 0; ring, by change (1 : ZMod (2 ^ r)) - 1 = 0; ring⟩

theorem e2rGen₁_add_e2rGen₃_mem_e2rFamily_six (r : ℕ) :
    e2rGen₁ r + e2rGen₃ r ∈ orbifoldSubgroup (e2rFamily r 6) := by
  rw [mem_orbifoldSubgroup_e2rFamily_six_iff]
  exact ⟨by change (1 : ZMod (2 ^ r)) + 1 = 2 * (1 + 0); ring,
    by change (0 : ZMod (2 ^ r)) + 0 = 2 * (0 + 0); ring⟩

theorem neg_nsmul_two_e2rGen₂_add_e2rGen₄_mem_e2rFamily_six (r : ℕ) :
    -(2 • e2rGen₂ r) + e2rGen₄ r ∈ orbifoldSubgroup (e2rFamily r 6) := by
  rw [mem_orbifoldSubgroup_e2rFamily_six_iff]
  exact ⟨by change -(2 • (0 : ZMod (2 ^ r))) + 0 = 2 * (-(2 • 0) + 0); ring,
    by change -(2 • (1 : ZMod (2 ^ r))) + 0 = 2 * (-(2 • 1) + 1); simp [two_mul]; ring⟩

/-- Uniform 2-qudit dimensions `(2^r, 2^r)` for the Appendix A counterexample. -/
def d₂ (r : ℕ) : Fin 2 → ℕ := fun _ ↦ 2 ^ r

theorem d₂_def (r : ℕ) :
    d₂ r = fun _ ↦ 2 ^ r := by rfl

@[simp] theorem d₂_apply (r : ℕ) (j : Fin 2) : d₂ r j = 2 ^ r := by rfl

instance instNeZeroD₂ (r : ℕ) (j : Fin 2) : NeZero (d₂ r j) := by
  rw [d₂_apply]; infer_instance

/-- **Appendix A Strong No-Go Lemma**: for $r \ge 2$, no additive homomorphism maps all seven
orbifold subgroups of $E_{2^r}$ to symplectic Lagrangian subgroups on two $2^r$-dimensional qudits.
-/
theorem no_lagrangian_map_e2r {r : ℕ} (hr : 2 ≤ r) :
    ¬ ∃ f : foldedBulk (FiniteQuadraticModule.dyadicU r) →+ AbelianPauli (d₂ r),
      ∀ i : Fin 7, IsSymplecticLagrangian (d₂ r) ((orbifoldSubgroup (e2rFamily r i)).map f) := by
  rintro ⟨f, hLag⟩
  have hIso : ∀ i : Fin 7, ∀ u ∈ (orbifoldSubgroup (e2rFamily r i)).map f,
      ∀ v ∈ (orbifoldSubgroup (e2rFamily r i)).map f, symplecticPairing (d₂ r) u v = 0 :=
    fun i ↦ (isSymplecticIsotropic_def _ _).mp (hLag i).isSymplecticIsotropic
  let v₁ := f (e2rGen₁ r); let v₂ := f (e2rGen₂ r)
  let v₃ := f (e2rGen₃ r); let v₄ := f (e2rGen₄ r); let ω := symplecticPairing (d₂ r)
  have h12 : ω v₁ v₂ = 0 := hIso 0 v₁ (AddSubgroup.mem_map_of_mem f (e2rGen₁_mem_e2rFamily_zero r))
    v₂ (AddSubgroup.mem_map_of_mem f (e2rGen₂_mem_e2rFamily_zero r))
  have h13 : ω v₁ v₃ = 0 := hIso 1 v₁ (AddSubgroup.mem_map_of_mem f (e2rGen₁_mem_e2rFamily_one r))
    v₃ (AddSubgroup.mem_map_of_mem f (e2rGen₃_mem_e2rFamily_one r))
  have h24 : ω v₂ v₄ = 0 := hIso 2 v₂ (AddSubgroup.mem_map_of_mem f (e2rGen₂_mem_e2rFamily_two r))
    v₄ (AddSubgroup.mem_map_of_mem f (e2rGen₄_mem_e2rFamily_two r))
  have h21 : ω v₂ v₁ = 0 := (symplecticPairing_swap (d₂ r) v₁ v₂).trans (by rw [h12, neg_zero])
  have h31 : ω v₃ v₁ = 0 := (symplecticPairing_swap (d₂ r) v₁ v₃).trans (by rw [h13, neg_zero])
  have h11 : ω v₁ v₁ = 0 := symplecticPairing_self (d₂ r) v₁
  have hc4 : ω v₁ v₄ + ω v₃ v₂ = 0 := by
    have h := hIso 4 _ (AddSubgroup.mem_map_of_mem f (e2rGen₁_add_e2rGen₂_mem_e2rFamily_four r))
      _ (AddSubgroup.mem_map_of_mem f (e2rGen₁_sub_e2rGen₃_add_e2rGen₄_mem_e2rFamily_four r))
    simp only [map_add, map_sub, char_add_apply] at h
    rw [h11, h13, h21, h24] at h; simp only [add_zero, zero_add, zero_sub] at h
    change -ω v₂ v₃ + ω v₁ v₄ = 0 at h
    rw [(symplecticPairing_swap (d₂ r) v₂ v₃).symm, add_comm] at h; exact h
  have hc5 : ω v₃ v₂ - ω v₃ v₄ = 0 := by
    simpa only [map_sub] using hIso 5 _
      (AddSubgroup.mem_map_of_mem f (e2rGen₃_mem_e2rFamily_five r))
      _ (AddSubgroup.mem_map_of_mem f (e2rGen₂_sub_e2rGen₄_mem_e2rFamily_five r))
  have hc6 : ω v₁ v₄ - 2 • ω v₃ v₂ + ω v₃ v₄ = 0 := by
    have h := hIso 6 _ (AddSubgroup.mem_map_of_mem f (e2rGen₁_add_e2rGen₃_mem_e2rFamily_six r))
      _ (AddSubgroup.mem_map_of_mem f (neg_nsmul_two_e2rGen₂_add_e2rGen₄_mem_e2rFamily_six r))
    simp only [map_add, map_neg, map_nsmul, char_add_apply, smul_add, neg_add] at h
    rw [h12, smul_zero, neg_zero, zero_add] at h
    exact (by abel : ω v₁ v₄ - 2 • ω v₃ v₂ + ω v₃ v₄ =
      -(2 • ω v₃ v₂) + (ω v₁ v₄ + ω v₃ v₄)).trans h
  have h2_14 : 2 • ω v₁ v₄ = 0 := by
    have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) hc4 hc5) hc6
    rw [zero_add, zero_add] at hsum
    rwa [show (ω v₁ v₄ + ω v₃ v₂) + (ω v₃ v₂ - ω v₃ v₄) +
        (ω v₁ v₄ - 2 • ω v₃ v₂ + ω v₃ v₄) = 2 • ω v₁ v₄ by rw [two_nsmul]; abel] at hsum
  have hv1_orth : v₁ ∈ symplecticOrthogonal (d₂ r) ((orbifoldSubgroup (e2rFamily r 3)).map f) := by
    rw [mem_symplecticOrthogonal_iff]; rintro w ⟨x, hx, rfl⟩
    rw [orbifoldSubgroup_e2rFamily_three_eq_closure hr] at hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl | rfl
      · rw [map_nsmul, map_nsmul, char_nsmul_apply]; change 2 • ω v₁ v₁ = 0; rw [h11, smul_zero]
      · rw [map_nsmul, map_nsmul, char_nsmul_apply]; change 2 • ω v₂ v₁ = 0; rw [h21, smul_zero]
      · rw [map_nsmul, map_nsmul, char_nsmul_apply]; change 2 ^ (r - 1) • ω v₃ v₁ = 0
        rw [h31, smul_zero]
      · rw [map_nsmul, map_nsmul, char_nsmul_apply]; change 2 ^ (r - 1) • ω v₄ v₁ = 0
        rw [symplecticPairing_swap (d₂ r) v₁ v₄, smul_neg]
        have hpow : ∀ m : ℕ, (2 * m) • ω v₁ v₄ = 0 := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih => rw [mul_add, mul_one, add_nsmul, ih, zero_add, h2_14]
        obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : r - 1 ≠ 0); rw [hk, hpow k, neg_zero]
    | zero => rw [map_zero, map_zero]; rfl
    | add x y _ _ ihx ihy =>
      rw [map_add, map_add, char_add_apply]; change ω (f x) v₁ + ω (f y) v₁ = 0
      rw [ihx, ihy, add_zero]
    | neg x _ ih =>
      rw [map_neg, map_neg, char_neg_apply]; change -(ω (f x) v₁) = 0; rw [ih, neg_zero]
  obtain ⟨x, hx, hfx⟩ := show v₁ ∈ (orbifoldSubgroup (e2rFamily r 3)).map f by
    rw [(isSymplecticLagrangian_def _ _).mp (hLag 3)]; exact hv1_orth
  have hpow_v1 : 2 ^ (r - 1) • v₁ = 0 := by
    rw [← hfx, ← map_nsmul, nsmul_pow_eq_zero_of_mem_e2rFamily_three hr hx, map_zero]
  have hcard0 : Nat.card (orbifoldSubgroup (e2rFamily r 0)) = ∏ j : Fin 2, d₂ r j := by
    rw [card_orbifoldSubgroup (FiniteQuadraticModule.isNondegenerate_dyadicU r),
      FiniteQuadraticModule.natCard_dyadicU, Fin.prod_univ_two, d₂_apply, d₂_apply]
  let _ : Fintype (orbifoldSubgroup (e2rFamily r 0)) := Fintype.ofFinite _
  let _ : Fintype ((orbifoldSubgroup (e2rFamily r 0)).map f) := Fintype.ofFinite _
  let g : orbifoldSubgroup (e2rFamily r 0) → (orbifoldSubgroup (e2rFamily r 0)).map f :=
    fun z ↦ ⟨f z.1, AddSubgroup.mem_map_of_mem f z.2⟩
  have hbij : Function.Bijective g := (Fintype.bijective_iff_surjective_and_card g).mpr
    ⟨fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ((isSymplecticLagrangian_iff_card _ _).mp (hLag 0)).2, hcard0]⟩
  have hpow_mem : 2 ^ (r - 1) • e2rGen₁ r ∈ orbifoldSubgroup (e2rFamily r 0) :=
    AddSubgroup.nsmul_mem _ (e2rGen₁_mem_e2rFamily_zero r) _
  have heq0 : (⟨2 ^ (r - 1) • e2rGen₁ r, hpow_mem⟩ : orbifoldSubgroup (e2rFamily r 0)) = 0 :=
    hbij.1 (Subtype.ext (by
      change f (2 ^ (r - 1) • e2rGen₁ r) = f (0 : foldedBulk (FiniteQuadraticModule.dyadicU r))
      rw [map_nsmul, map_zero]; exact hpow_v1))
  have hcoord := congrArg (fun z : orbifoldSubgroup (e2rFamily r 0) ↦ z.1.1.2) heq0
  change 2 ^ (r - 1) • (1 : ZMod (2 ^ r)) = (0 : ZMod (2 ^ r)) at hcoord
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hcoord
  exact Nat.not_dvd_of_pos_of_lt (pow_pos (by decide : 0 < 2) (r - 1))
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hcoord

/-- **Appendix A No-Go Theorem**: for $r \ge 2$, there is no additive homomorphism
`foldedBulk (dyadicU r) →+ AbelianPauli (d₂ r)` that is injective on the Cardy subgroup and maps
all seven orbifolds of $E_{2^r}$ to Lagrangian Pauli subgroups. -/
theorem no_universal_code_embedding_e2r {r : ℕ} (hr : 2 ≤ r) :
    ¬ ∃ f : foldedBulk (FiniteQuadraticModule.dyadicU r) →+ AbelianPauli (d₂ r),
      Set.InjOn f (orbifoldSubgroup (e2rFamily r 0)) ∧
        ∀ i : Fin 7, IsSymplecticLagrangian (d₂ r) ((orbifoldSubgroup (e2rFamily r i)).map f) :=
  fun ⟨f, _, hLag⟩ ↦ no_lagrangian_map_e2r hr ⟨f, hLag⟩

/-! ### 2. Sharpness at $r = 1$: Full Orbifold-Graph Embedding of $E_2$ -/

/-- Explicit additive equivalence `foldedBulk (dyadicU 1) ≃+ AbelianPauli (fun _ : Fin 2 ↦ 2)`
sending `e₁ ↦ Z₁`, `e₂ ↦ Z₂`, `e₃ ↦ Z₁ X₂`, `e₄ ↦ X₁`. -/
def e2FullEmbeddingEquiv :
    foldedBulk (FiniteQuadraticModule.dyadicU 1) ≃+ AbelianPauli (fun _ : Fin 2 ↦ 2) where
  toFun pq := (![pq.2.1 - pq.1.1, pq.2.2 - pq.1.2], ![pq.2.2, pq.1.1])
  invFun uv := ((uv.2 1, uv.2 0 - uv.1 1), (uv.1 0 + uv.2 1, uv.2 0))
  left_inv pq := Prod.ext (Prod.ext rfl (by dsimp; abel)) (Prod.ext (by dsimp; abel) rfl)
  right_inv uv := Prod.ext
    (by rw [funext_iff, Fin.forall_fin_two]; dsimp; constructor <;> abel)
    (by rw [funext_iff, Fin.forall_fin_two]; exact ⟨rfl, rfl⟩)
  map_add' x y := Prod.ext
    (by rw [funext_iff, Fin.forall_fin_two]; constructor <;>
      (change (_ + _) - (_ + _) = _; simp; abel))
    (by rw [funext_iff, Fin.forall_fin_two]; exact ⟨rfl, rfl⟩)

theorem e2FullEmbeddingEquiv_def :
    (e2FullEmbeddingEquiv :
        foldedBulk (FiniteQuadraticModule.dyadicU 1) → AbelianPauli (fun _ : Fin 2 ↦ 2)) =
      fun pq ↦ (![pq.2.1 - pq.1.1, pq.2.2 - pq.1.2], ![pq.2.2, pq.1.1]) := by rfl
@[simp] theorem e2FullEmbeddingEquiv_apply (pq : foldedBulk (FiniteQuadraticModule.dyadicU 1)) :
    e2FullEmbeddingEquiv pq = (![pq.2.1 - pq.1.1, pq.2.2 - pq.1.2], ![pq.2.2, pq.1.1]) := by rfl
@[simp] theorem e2FullEmbeddingEquiv_symm_apply (uv : AbelianPauli (fun _ : Fin 2 ↦ 2)) :
    e2FullEmbeddingEquiv.symm uv = ((uv.2 1, uv.2 0 - uv.1 1), (uv.1 0 + uv.2 1, uv.2 0)) := by rfl

theorem e2FullEmbeddingEquiv_gen₁ : e2FullEmbeddingEquiv (e2rGen₁ 1) = (![0, 0], ![1, 0]) := by
  ext j <;> fin_cases j <;> decide
theorem e2FullEmbeddingEquiv_gen₂ : e2FullEmbeddingEquiv (e2rGen₂ 1) = (![0, 0], ![0, 1]) := by
  ext j <;> fin_cases j <;> decide
theorem e2FullEmbeddingEquiv_gen₃ : e2FullEmbeddingEquiv (e2rGen₃ 1) = (![0, 1], ![1, 0]) := by
  ext j <;> fin_cases j <;> decide
theorem e2FullEmbeddingEquiv_gen₄ : e2FullEmbeddingEquiv (e2rGen₄ 1) = (![1, 0], ![0, 0]) := by
  ext j <;> fin_cases j <;> decide

private theorem zmod2_eq_zero_or_one (x : ZMod (2 ^ 1)) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private theorem zmod2_add_self (x : ZMod (2 ^ 1)) : x + x = 0 := by fin_cases x <;> rfl

private theorem dyadicU_one_elem_cases (x : FiniteQuadraticModule.dyadicU 1) :
    x = 0 ∨ x = (0, 1) ∨ x = (1, 0) ∨ x = (1, 1) := by
  rcases x with ⟨a, b⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

private theorem dyadicU_one_addSubgroup_cases (Q : AddSubgroup (FiniteQuadraticModule.dyadicU 1)) :
    Q = ⊥ ∨ Q = AddSubgroup.zmultiples (0, 1) ∨ Q = AddSubgroup.zmultiples (1, 0) ∨
      Q = AddSubgroup.zmultiples (1, -1) ∨ Q = ⊤ := by
  by_cases h01 : ((0, 1) : FiniteQuadraticModule.dyadicU 1) ∈ Q
  · by_cases h10 : ((1, 0) : FiniteQuadraticModule.dyadicU 1) ∈ Q
    · right; right; right; right; rw [eq_top_iff]; intro x _
      rcases dyadicU_one_elem_cases x with rfl | rfl | rfl | rfl
      · exact Q.zero_mem
      · exact h01
      · exact h10
      · exact (show ((1, 1) : ZMod (2 ^ 1) × ZMod (2 ^ 1)) = (1, 0) + (0, 1) by decide) ▸
          Q.add_mem h10 h01
    · right; left; refine le_antisymm (fun x hx ↦ ?_) (AddSubgroup.zmultiples_le.mpr h01)
      rcases dyadicU_one_elem_cases x with rfl | rfl | rfl | rfl
      · exact AddSubgroup.zero_mem _
      · exact AddSubgroup.mem_zmultiples _
      · exact absurd hx h10
      · exact absurd ((show ((1, 0) : ZMod (2 ^ 1) × ZMod (2 ^ 1)) = (1, 1) - (0, 1) by decide) ▸
          Q.sub_mem hx h01) h10
  · by_cases h10 : ((1, 0) : FiniteQuadraticModule.dyadicU 1) ∈ Q
    · right; right; left; refine le_antisymm (fun x hx ↦ ?_) (AddSubgroup.zmultiples_le.mpr h10)
      rcases dyadicU_one_elem_cases x with rfl | rfl | rfl | rfl
      · exact AddSubgroup.zero_mem _
      · exact absurd hx h01
      · exact AddSubgroup.mem_zmultiples _
      · exact absurd ((show ((0, 1) : ZMod (2 ^ 1) × ZMod (2 ^ 1)) = (1, 1) - (1, 0) by decide) ▸
          Q.sub_mem hx h10) h01
    · by_cases h11 : ((1, 1) : FiniteQuadraticModule.dyadicU 1) ∈ Q
      · have h1m1 : ((1, -1) : FiniteQuadraticModule.dyadicU 1) = (1, 1) := Prod.ext rfl (by decide)
        right; right; right; left; refine le_antisymm (fun x hx ↦ ?_)
          (AddSubgroup.zmultiples_le.mpr (h1m1.symm ▸ h11))
        rcases dyadicU_one_elem_cases x with rfl | rfl | rfl | rfl
        · exact AddSubgroup.zero_mem _
        · exact absurd hx h01
        · exact absurd hx h10
        · exact h1m1 ▸ AddSubgroup.mem_zmultiples _
      · left; rw [eq_bot_iff]; intro x hx
        rcases dyadicU_one_elem_cases x with rfl | rfl | rfl | rfl
        exacts [rfl, absurd hx h01, absurd hx h10, absurd hx h11]

private theorem dyadicU_one_lagrangian_card
    (L : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.dyadicU 1)) //
      (foldedBulk (FiniteQuadraticModule.dyadicU 1)).IsLagrangian L}) : Nat.card L.1 = 4 := by
  have hsq := FiniteBilinearModule.IsLagrangian.card_sq _ L.2.toFiniteBilinearModule
    ((isNondegenerate_foldedBulk _).mpr (FiniteQuadraticModule.isNondegenerate_dyadicU 1))
  change Nat.card L.1 ^ 2 =
    Nat.card (FiniteQuadraticModule.dyadicU 1 × FiniteQuadraticModule.dyadicU 1) at hsq
  rw [Nat.card_prod, FiniteQuadraticModule.natCard_dyadicU] at hsq; nlinarith

private theorem dyadicU_one_lagrangian_eq_of_le
    {L : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.dyadicU 1)) //
      (foldedBulk (FiniteQuadraticModule.dyadicU 1)).IsLagrangian L}}
    (i : Fin 7) (hle : L.1 ≤ orbifoldSubgroup (e2rFamily 1 i)) :
    L.1 = orbifoldSubgroup (e2rFamily 1 i) := by
  let _ : Fintype L.1 := Fintype.ofFinite _
  let _ : Fintype (orbifoldSubgroup (e2rFamily 1 i)) := Fintype.ofFinite _
  have hcard : Nat.card L.1 = Nat.card (orbifoldSubgroup (e2rFamily 1 i)) := by
    rw [dyadicU_one_lagrangian_card L,
      card_orbifoldSubgroup (FiniteQuadraticModule.isNondegenerate_dyadicU 1),
      FiniteQuadraticModule.natCard_dyadicU]; decide
  exact AddSubgroup.eq_of_le_of_card_ge hle hcard.ge

/-- Exhaustive classification of the 6 Lagrangian subgroups of `foldedBulk (dyadicU 1)`. -/
theorem e2_lagrangian_exhaustive
    (L : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.dyadicU 1)) //
      (foldedBulk (FiniteQuadraticModule.dyadicU 1)).IsLagrangian L}) :
    L.1 = orbifoldSubgroup (e2rFamily 1 0) ∨ L.1 = orbifoldSubgroup (e2rFamily 1 1) ∨
      L.1 = orbifoldSubgroup (e2rFamily 1 2) ∨ L.1 = orbifoldSubgroup (e2rFamily 1 4) ∨
      L.1 = orbifoldSubgroup (e2rFamily 1 5) ∨ L.1 = orbifoldSubgroup (e2rFamily 1 6) := by
  let diff : foldedBulk (FiniteQuadraticModule.dyadicU 1) →+ FiniteQuadraticModule.dyadicU 1 :=
    AddMonoidHom.mk' (fun pq ↦ pq.2 - pq.1) fun x y ↦ by
      change (x.2 + y.2) - (x.1 + y.1) = (x.2 - x.1) + (y.2 - y.1); abel
  have hIsoQ : ∀ pq ∈ L.1, (pq.1.1 : ZMod 2) * pq.1.2 = pq.2.1 * pq.2.2 := fun pq hpq ↦ by
    have hq := ((foldedBulk (FiniteQuadraticModule.dyadicU 1)).isIsotropic_def).mp
      L.2.isIsotropic pq hpq
    rw [foldedBulk_quadratic, dyadicU_quadratic_apply, dyadicU_quadratic_apply, sub_eq_zero] at hq
    exact ZMod.toRatAddCircle_injective 2 hq
  have hIsoB : ∀ x ∈ L.1, ∀ y ∈ L.1,
      (x.1.1 : ZMod 2) * y.1.2 + y.1.1 * x.1.2 = x.2.1 * y.2.2 + y.2.1 * x.2.2 :=
    fun x hx y hy ↦ by
      have hb := ((foldedBulk
        (FiniteQuadraticModule.dyadicU 1)).toFiniteBilinearModule.isIsotropic_def).mp
        L.2.isIsotropic.toFiniteBilinearModule x hx y hy
      rw [foldedBulk_pairing, dyadicU_pairing_apply, dyadicU_pairing_apply, sub_eq_zero] at hb
      exact ZMod.toRatAddCircle_injective 2 hb
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h1m1 : (-1 : ZMod 2) = 1 := by decide
  rcases dyadicU_one_addSubgroup_cases (L.1.map diff) with hQ | hQ | hQ | hQ | hQ
  · left; refine dyadicU_one_lagrangian_eq_of_le 0 fun pq hpq ↦ ?_
    rw [mem_orbifoldSubgroup_e2rFamily_zero_iff]
    exact (sub_eq_zero.mp (AddSubgroup.mem_bot.mp (hQ ▸ AddSubgroup.mem_map_of_mem diff hpq))).symm
  · right; left; refine dyadicU_one_lagrangian_eq_of_le 1 fun pq hpq ↦ ?_
    rw [mem_orbifoldSubgroup_e2rFamily_one_iff]
    obtain ⟨w, hw, hwd⟩ := (hQ ▸ AddSubgroup.mem_zmultiples _ :
      ((0, 1) : FiniteQuadraticModule.dyadicU 1) ∈ L.1.map diff)
    have h1 := congrArg Prod.fst hwd; change (w.2.1 : ZMod 2) - w.1.1 = 0 at h1
    have h2 := congrArg Prod.snd hwd; change (w.2.2 : ZMod 2) - w.1.2 = 1 at h2
    have hwq : w.2.1 = w.1.1 ∧ w.2.2 = w.1.2 + 1 := ⟨eq_of_sub_eq_zero h1, by linear_combination h2⟩
    have hw1 : (w.1.1 : ZMod 2) = 0 := by
      have hq := hIsoQ w hw; rw [hwq.1, hwq.2] at hq; linear_combination -hq
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hQ ▸ AddSubgroup.mem_map_of_mem diff hpq)
    have hk1 := congrArg Prod.fst hk
    change k • (0 : ZMod 2) = pq.2.1 - pq.1.1 at hk1; rw [smul_zero] at hk1
    have hpq1 : (pq.1.1 : ZMod 2) = pq.2.1 := (sub_eq_zero.mp hk1.symm).symm
    have hb := hIsoB pq hpq w hw; rw [hwq.1, hwq.2, hw1, hpq1] at hb
    have hq1 : (pq.2.1 : ZMod 2) = 0 := by linear_combination -hb
    exact ⟨hpq1.trans hq1, hq1⟩
  · right; right; left; refine dyadicU_one_lagrangian_eq_of_le 2 fun pq hpq ↦ ?_
    rw [mem_orbifoldSubgroup_e2rFamily_two_iff]
    obtain ⟨w, hw, hwd⟩ := (hQ ▸ AddSubgroup.mem_zmultiples _ :
      ((1, 0) : FiniteQuadraticModule.dyadicU 1) ∈ L.1.map diff)
    have h1 := congrArg Prod.fst hwd; change (w.2.1 : ZMod 2) - w.1.1 = 1 at h1
    have h2 := congrArg Prod.snd hwd; change (w.2.2 : ZMod 2) - w.1.2 = 0 at h2
    have hwq : w.2.1 = w.1.1 + 1 ∧ w.2.2 = w.1.2 := ⟨by linear_combination h1, eq_of_sub_eq_zero h2⟩
    have hw2 : (w.1.2 : ZMod 2) = 0 := by
      have hq := hIsoQ w hw; rw [hwq.1, hwq.2] at hq; linear_combination -hq
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hQ ▸ AddSubgroup.mem_map_of_mem diff hpq)
    have hk2 := congrArg Prod.snd hk
    change k • (0 : ZMod 2) = pq.2.2 - pq.1.2 at hk2; rw [smul_zero] at hk2
    have hpq2 : (pq.1.2 : ZMod 2) = pq.2.2 := (sub_eq_zero.mp hk2.symm).symm
    have hb := hIsoB pq hpq w hw; rw [hwq.1, hwq.2, hw2, hpq2] at hb
    have hq2 : (pq.2.2 : ZMod 2) = 0 := by linear_combination -hb
    exact ⟨hpq2.trans hq2, hq2⟩
  · right; right; right; left; refine dyadicU_one_lagrangian_eq_of_le 4 fun pq hpq ↦ ?_
    rw [mem_orbifoldSubgroup_e2rFamily_four_iff]
    obtain ⟨w, hw, hwd⟩ := (hQ ▸ AddSubgroup.mem_zmultiples _ :
      ((1, -1) : FiniteQuadraticModule.dyadicU 1) ∈ L.1.map diff)
    have h1 := congrArg Prod.fst hwd; change (w.2.1 : ZMod 2) - w.1.1 = 1 at h1
    have h2 := congrArg Prod.snd hwd; change (w.2.2 : ZMod 2) - w.1.2 = -1 at h2; rw [h1m1] at h2
    have hw1' : (w.2.1 : ZMod 2) = w.1.1 + 1 := by linear_combination h1
    have hw2' : (w.2.2 : ZMod 2) = w.1.2 + 1 := by linear_combination h2
    have hwb : (w.1.2 : ZMod 2) = w.1.1 + 1 := by
      have hq := hIsoQ w hw; rw [hw1', hw2'] at hq; linear_combination hq + w.1.2 * h2z
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hQ ▸ AddSubgroup.mem_map_of_mem diff hpq)
    have hk1 := congrArg Prod.fst hk; change k • (1 : ZMod 2) = pq.2.1 - pq.1.1 at hk1
    have hk2 := congrArg Prod.snd hk; change k • (-1 : ZMod 2) = pq.2.2 - pq.1.2 at hk2
    have hsum : (pq.2.1 : ZMod 2) - pq.1.1 + (pq.2.2 - pq.1.2) = 0 := by
      rw [← hk1, ← hk2, smul_neg, add_neg_cancel]
    have hb := hIsoB pq hpq w hw; rw [hw1', hw2', hwb] at hb
    have h12 : (pq.1.1 : ZMod 2) = pq.2.2 := by linear_combination hb + w.1.1 * hsum + pq.2.1 * h2z
    exact ⟨h12, by linear_combination -hsum - h12⟩
  · right; right; right; right
    obtain ⟨w₁, hw₁, hwd₁⟩ :=
      (hQ ▸ trivial : ((1, 0) : FiniteQuadraticModule.dyadicU 1) ∈ L.1.map diff)
    obtain ⟨w₂, hw₂, hwd₂⟩ :=
      (hQ ▸ trivial : ((0, 1) : FiniteQuadraticModule.dyadicU 1) ∈ L.1.map diff)
    have hw₁1 := congrArg Prod.fst hwd₁; change (w₁.2.1 : ZMod 2) - w₁.1.1 = 1 at hw₁1
    have hw₁2' := congrArg Prod.snd hwd₁; change (w₁.2.2 : ZMod 2) - w₁.1.2 = 0 at hw₁2'
    have hw₂1' := congrArg Prod.fst hwd₂; change (w₂.2.1 : ZMod 2) - w₂.1.1 = 0 at hw₂1'
    have hw₂2 := congrArg Prod.snd hwd₂; change (w₂.2.2 : ZMod 2) - w₂.1.2 = 1 at hw₂2
    have hw₁q : (w₁.2.1 : ZMod 2) = w₁.1.1 + 1 ∧ (w₁.2.2 : ZMod 2) = w₁.1.2 :=
      ⟨by linear_combination hw₁1, eq_of_sub_eq_zero hw₁2'⟩
    have hw₂q : (w₂.2.1 : ZMod 2) = w₂.1.1 ∧ (w₂.2.2 : ZMod 2) = w₂.1.2 + 1 :=
      ⟨eq_of_sub_eq_zero hw₂1', by linear_combination hw₂2⟩
    have hw₁2 : (w₁.1.2 : ZMod 2) = 0 := by
      have hq := hIsoQ w₁ hw₁; rw [hw₁q.1, hw₁q.2] at hq; linear_combination -hq
    have hw₂1 : (w₂.1.1 : ZMod 2) = 0 := by
      have hq := hIsoQ w₂ hw₂; rw [hw₂q.1, hw₂q.2] at hq; linear_combination -hq
    have hsum1 : (w₁.1.1 : ZMod 2) + w₂.1.2 = 1 := by
      have hb := hIsoB w₁ hw₁ w₂ hw₂; rw [hw₁q.1, hw₁q.2, hw₂q.1, hw₂q.2, hw₁2, hw₂1] at hb
      linear_combination -hb - h2z
    rcases zmod2_eq_zero_or_one w₁.1.1 with hp1 | hp1
    · right; refine dyadicU_one_lagrangian_eq_of_le 6 fun pq hpq ↦ ?_
      rw [mem_orbifoldSubgroup_e2rFamily_six_iff]
      have hr2 : (w₂.1.2 : ZMod 2) = 1 := by rw [hp1, zero_add] at hsum1; exact hsum1
      have hb1 := hIsoB pq hpq w₁ hw₁; rw [hw₁q.1, hw₁q.2, hw₁2, hp1] at hb1
      have hq2 : (pq.2.2 : ZMod 2) = 0 := by linear_combination -hb1
      have hb2 := hIsoB pq hpq w₂ hw₂; rw [hw₂q.1, hw₂q.2, hw₂1, hr2] at hb2
      have hp1' : (pq.1.1 : ZMod 2) = 0 := by linear_combination hb2 + pq.2.1 * h2z
      exact ⟨by change (pq.2.2 : ZMod 2) = (2 : ZMod 2) * pq.1.2; rw [hq2, h2z, zero_mul],
        by change (pq.1.1 : ZMod 2) = (2 : ZMod 2) * pq.2.1; rw [hp1', h2z, zero_mul]⟩
    · left; refine dyadicU_one_lagrangian_eq_of_le 5 fun pq hpq ↦ ?_
      rw [mem_orbifoldSubgroup_e2rFamily_five_iff]
      have hr2 : (w₂.1.2 : ZMod 2) = 0 := by linear_combination hsum1 - hp1
      have hb1 := hIsoB pq hpq w₁ hw₁; rw [hw₁q.1, hw₁q.2, hw₁2, hp1] at hb1
      have hb2 := hIsoB pq hpq w₂ hw₂; rw [hw₂q.1, hw₂q.2, hw₂1, hr2] at hb2
      exact ⟨by linear_combination hb1 + pq.2.2 * h2z, by linear_combination -hb2⟩

private theorem isSymplecticIsotropic_map_e2
    {H : AddSubgroup (foldedBulk (FiniteQuadraticModule.dyadicU 1))}
    (hcard : Nat.card H = 4) {a b : foldedBulk (FiniteQuadraticModule.dyadicU 1)}
    (ha : a ∈ H) (hb : b ∈ H) (u v : AbelianPauli (fun _ : Fin 2 ↦ 2))
    (hu : e2FullEmbeddingEquiv a = u) (hv : e2FullEmbeddingEquiv b = v)
    (hcheck : (u.1 0 ≠ 0 ∨ u.1 1 ≠ 0 ∨ u.2 0 ≠ 0 ∨ u.2 1 ≠ 0) ∧
      (v.1 0 ≠ 0 ∨ v.1 1 ≠ 0 ∨ v.2 0 ≠ 0 ∨ v.2 1 ≠ 0) ∧
      (u.1 0 ≠ v.1 0 ∨ u.1 1 ≠ v.1 1 ∨ u.2 0 ≠ v.2 0 ∨ u.2 1 ≠ v.2 1) ∧
      u.2 0 * v.1 0 - u.1 0 * v.2 0 + (u.2 1 * v.1 1 - u.1 1 * v.2 1) = 0) :
    IsSymplecticIsotropic (fun _ : Fin 2 ↦ 2) (H.map e2FullEmbeddingEquiv.toAddMonoidHom) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hcheck
  have hv0 : v ≠ 0 := by rintro rfl; simp at hcheck
  have huv : u ≠ v := by rintro rfl; simp at hcheck
  have ha0 : a ≠ 0 := fun h ↦ hu0 (by rw [← hu, h, map_zero])
  have hb0 : b ≠ 0 := fun h ↦ hv0 (by rw [← hv, h, map_zero])
  have hab : a ≠ b := fun h ↦ huv (by rw [← hu, ← hv, h])
  have hab0 : a + b ≠ 0 := fun heq ↦ by
    have h2b : b + b = 0 := by
      rcases b with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
      exact Prod.ext (Prod.ext (zmod2_add_self b1) (zmod2_add_self b2))
        (Prod.ext (zmod2_add_self b3) (zmod2_add_self b4))
    exact hab (by calc a = a + (b + b) := by rw [h2b, add_zero]
      _ = (a + b) + b := (add_assoc a b b).symm
      _ = b := by rw [heq, zero_add])
  let _ : Fintype H := Fintype.ofFinite H
  classical
  have hmem4 : ∀ x ∈ H, x = 0 ∨ x = a ∨ x = b ∨ x = a + b := fun x hx ↦ by
    let S : Finset H := {0, ⟨a, ha⟩, ⟨b, hb⟩, ⟨a + b, H.add_mem ha hb⟩}
    have hne1 : (⟨b, hb⟩ : H) ∉ ({⟨a + b, H.add_mem ha hb⟩} : Finset H) := by
      simp only [Finset.mem_singleton, Subtype.ext_iff]
      intro h; exact ha0 (add_eq_right.mp h.symm)
    have hne2 : (⟨a, ha⟩ : H) ∉ ({⟨b, hb⟩, ⟨a + b, H.add_mem ha hb⟩} : Finset H) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, hab, false_or]
      intro h; exact hb0 (add_eq_left.mp h.symm)
    have hne3 : (0 : H) ∉ ({⟨a, ha⟩, ⟨b, hb⟩, ⟨a + b, H.add_mem ha hb⟩} : Finset H) := by
      simp [Subtype.ext_iff, ha0.symm, hb0.symm, hab0.symm]
    have hScard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem hne3, Finset.card_insert_of_notMem hne2,
        Finset.card_insert_of_notMem hne1, Finset.card_singleton]
    have hxS : (⟨x, hx⟩ : H) ∈ S :=
      (Finset.eq_univ_of_card S (by rw [hScard, ← Nat.card_eq_fintype_card, hcard])) ▸
        Finset.mem_univ _
    simpa [S, Subtype.ext_iff] using hxS
  have hωab : symplecticPairing (fun _ : Fin 2 ↦ 2)
      (e2FullEmbeddingEquiv a) (e2FullEmbeddingEquiv b) = 0 := by
    rw [hu, hv, symplecticPairing_uniform_eq, uniformSymplecticForm_apply, Fin.sum_univ_two,
      hcheck.2.2.2, map_zero]
  have hωba : symplecticPairing (fun _ : Fin 2 ↦ 2)
      (e2FullEmbeddingEquiv b) (e2FullEmbeddingEquiv a) = 0 := by
    rw [symplecticPairing_swap, hωab, neg_zero]
  rw [isSymplecticIsotropic_def]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  rcases hmem4 x hx with rfl | rfl | rfl | rfl <;> rcases hmem4 y hy with rfl | rfl | rfl | rfl <;>
    simp only [map_zero, char_zero_apply, map_add, char_add_apply,
      symplecticPairing_self, hωab, hωba, add_zero]

/-- Every Lagrangian subgroup of `foldedBulk (dyadicU 1)` maps to a Lagrangian Pauli subgroup of
`AbelianPauli (fun _ : Fin 2 ↦ 2)` under `e2FullEmbeddingEquiv`. -/
theorem e2_map_isSymplecticLagrangian
    (L : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.dyadicU 1)) //
      (foldedBulk (FiniteQuadraticModule.dyadicU 1)).IsLagrangian L}) :
    IsSymplecticLagrangian (fun _ : Fin 2 ↦ 2) (L.1.map e2FullEmbeddingEquiv.toAddMonoidHom) := by
  rw [isSymplecticLagrangian_iff_card]
  have hcardL := dyadicU_one_lagrangian_card L
  have hcard : Nat.card (L.1.map e2FullEmbeddingEquiv.toAddMonoidHom) = ∏ _ : Fin 2, 2 := by
    rw [Nat.card_congr (L.1.equivMapOfInjective e2FullEmbeddingEquiv.toAddMonoidHom
      e2FullEmbeddingEquiv.injective).toEquiv |>.symm, hcardL]; decide
  refine ⟨?_, hcard⟩
  rcases e2_lagrangian_exhaustive L with hL | hL | hL | hL | hL | hL <;> rw [hL]
  · exact isSymplecticIsotropic_map_e2 (hL ▸ hcardL) (e2rGen₁_mem_e2rFamily_zero 1)
      (e2rGen₂_mem_e2rFamily_zero 1) (![0, 0], ![1, 0]) (![0, 0], ![0, 1])
      e2FullEmbeddingEquiv_gen₁ e2FullEmbeddingEquiv_gen₂ (by decide)
  · exact isSymplecticIsotropic_map_e2 (hL ▸ hcardL) (e2rGen₁_mem_e2rFamily_one 1)
      (e2rGen₃_mem_e2rFamily_one 1) (![0, 0], ![1, 0]) (![0, 1], ![1, 0])
      e2FullEmbeddingEquiv_gen₁ e2FullEmbeddingEquiv_gen₃ (by decide)
  · exact isSymplecticIsotropic_map_e2 (hL ▸ hcardL) (e2rGen₂_mem_e2rFamily_two 1)
      (e2rGen₄_mem_e2rFamily_two 1) (![0, 0], ![0, 1]) (![1, 0], ![0, 0])
      e2FullEmbeddingEquiv_gen₂ e2FullEmbeddingEquiv_gen₄ (by decide)
  · exact isSymplecticIsotropic_map_e2 (hL ▸ hcardL) (e2rGen₁_add_e2rGen₂_mem_e2rFamily_four 1)
      (e2rGen₁_sub_e2rGen₃_add_e2rGen₄_mem_e2rFamily_four 1) (![0, 0], ![1, 1]) (![1, 1], ![0, 0])
      (by rw [map_add, e2FullEmbeddingEquiv_gen₁, e2FullEmbeddingEquiv_gen₂]
          ext j <;> fin_cases j <;> decide)
      (by rw [map_add, map_sub, e2FullEmbeddingEquiv_gen₁, e2FullEmbeddingEquiv_gen₃,
            e2FullEmbeddingEquiv_gen₄]; ext j <;> fin_cases j <;> decide) (by decide)
  · exact isSymplecticIsotropic_map_e2 (hL ▸ hcardL) (e2rGen₃_mem_e2rFamily_five 1)
      (e2rGen₂_sub_e2rGen₄_mem_e2rFamily_five 1) (![0, 1], ![1, 0]) (![1, 0], ![0, 1])
      e2FullEmbeddingEquiv_gen₃
      (by rw [map_sub, e2FullEmbeddingEquiv_gen₂, e2FullEmbeddingEquiv_gen₄]
          ext j <;> fin_cases j <;> decide) (by decide)
  · exact isSymplecticIsotropic_map_e2 (hL ▸ hcardL) (e2rGen₁_add_e2rGen₃_mem_e2rFamily_six 1)
      (neg_nsmul_two_e2rGen₂_add_e2rGen₄_mem_e2rFamily_six 1) (![0, 1], ![0, 0]) (![1, 0], ![0, 0])
      (by rw [map_add, e2FullEmbeddingEquiv_gen₁, e2FullEmbeddingEquiv_gen₃]
          ext j <;> fin_cases j <;> decide)
      (by rw [map_add, map_neg, map_nsmul, e2FullEmbeddingEquiv_gen₂, e2FullEmbeddingEquiv_gen₄]
          ext j <;> fin_cases j <;> decide) (by decide)

/-- Vertex map for the full $E_2$ graph embedding into `codeGraph (fun _ : Fin 2 ↦ 2)`. -/
noncomputable def e2FullGraphVertex
    (L : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.dyadicU 1)) //
      (foldedBulk (FiniteQuadraticModule.dyadicU 1)).IsLagrangian L}) :
    {W : AddSubgroup (AbelianPauli (fun _ : Fin 2 ↦ 2)) //
      IsSymplecticLagrangian (fun _ : Fin 2 ↦ 2) W} :=
  ⟨L.1.map e2FullEmbeddingEquiv.toAddMonoidHom, e2_map_isSymplecticLagrangian L⟩

@[simp] theorem e2FullGraphVertex_coe
    (L : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.dyadicU 1)) //
      (foldedBulk (FiniteQuadraticModule.dyadicU 1)).IsLagrangian L}) :
    (e2FullGraphVertex L).1 = L.1.map e2FullEmbeddingEquiv.toAddMonoidHom := by rfl

theorem e2FullGraphVertex_injective : Function.Injective e2FullGraphVertex := fun _ _ h ↦
  Subtype.ext (AddSubgroup.map_injective e2FullEmbeddingEquiv.injective (congrArg Subtype.val h))

/-- **Sharpness at $r = 1$**: full orbifold-graph embedding of $E_2$ into the 2-qubit code graph.
-/
noncomputable def e2FullGraphEmbedding :
    orbifoldGraph (FiniteQuadraticModule.dyadicU 1) ↪g codeGraph (fun _ : Fin 2 ↦ 2) where
  toFun := e2FullGraphVertex
  inj' := e2FullGraphVertex_injective
  map_rel_iff' := by
    intro L₁ L₂
    change (codeGraph (fun _ : Fin 2 ↦ 2)).Adj (e2FullGraphVertex L₁) (e2FullGraphVertex L₂) ↔
      (orbifoldGraph (FiniteQuadraticModule.dyadicU 1)).Adj L₁ L₂
    rw [codeGraph_adj, orbifoldGraph_adj_iff, e2FullGraphVertex_coe, e2FullGraphVertex_coe,
      ← AddSubgroup.map_inf L₁.1 L₂.1 e2FullEmbeddingEquiv.toAddMonoidHom
        e2FullEmbeddingEquiv.injective,
      Nat.card_congr ((L₁.1 ⊓ L₂.1).equivMapOfInjective e2FullEmbeddingEquiv.toAddMonoidHom
        e2FullEmbeddingEquiv.injective).toEquiv |>.symm]
    exact ⟨fun ⟨hne, hc⟩ ↦ ⟨fun h ↦ hne (congrArg e2FullGraphVertex h), hc⟩,
      fun ⟨hne, hc⟩ ↦ ⟨fun h ↦ hne (e2FullGraphVertex_injective h), hc⟩⟩

@[simp] theorem e2FullGraphEmbedding_apply
    (L : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.dyadicU 1)) //
      (foldedBulk (FiniteQuadraticModule.dyadicU 1)).IsLagrangian L}) :
    e2FullGraphEmbedding L = e2FullGraphVertex L := by rfl

/-- Edge-label isomorphism for `e2FullGraphEmbedding`. -/
noncomputable def e2FullEdgeLabelEquiv
    (L₁ L₂ : {L : AddSubgroup (foldedBulk (FiniteQuadraticModule.dyadicU 1)) //
      (foldedBulk (FiniteQuadraticModule.dyadicU 1)).IsLagrangian L}) :
    orbifoldEdgeLabel L₁ L₂ ≃+
      codeEdgeLabel (e2FullGraphEmbedding L₁) (e2FullGraphEmbedding L₂) :=
  (AddEquiv.addSubgroupCongr (orbifoldEdgeLabel_apply L₁ L₂)).trans
    (((L₁.1 ⊓ L₂.1).equivMapOfInjective e2FullEmbeddingEquiv.toAddMonoidHom
      e2FullEmbeddingEquiv.injective).trans
      (AddEquiv.addSubgroupCongr
        ((AddSubgroup.map_inf L₁.1 L₂.1 e2FullEmbeddingEquiv.toAddMonoidHom
          e2FullEmbeddingEquiv.injective).trans
          (codeEdgeLabel_apply (e2FullGraphEmbedding L₁) (e2FullGraphEmbedding L₂)).symm)))

/-! ### 3. Appendix C: Non-Self-Dual Codes on Squared Dimensions -/

/-- Squared qudit dimensions `fun j ↦ (β.quditDims j) ^ 2` for Appendix C. -/
def sqDims (β : MTCDecomposition) : β.quditIdx → ℕ := fun j ↦ (β.quditDims j) ^ 2

theorem sqDims_def (β : MTCDecomposition) : sqDims β = fun j ↦ (β.quditDims j) ^ 2 := by rfl

@[simp] theorem sqDims_apply (β : MTCDecomposition) (j : β.quditIdx) :
    sqDims β j = (β.quditDims j) ^ 2 := by rfl

instance instNeZeroSqDims (β : MTCDecomposition) (j : β.quditIdx) : NeZero (sqDims β j) := by
  rw [sqDims_apply]; infer_instance

private def hadamardScaleZMod (n m : ℕ) [NeZero n] (hm : m = n ^ 2) : ZMod n →+ ZMod m where
  toFun x := ((n * x.val : ℕ) : ZMod m)
  map_zero' := by simp
  map_add' x y := by
    subst hm; rw [ZMod.val_add]
    have hdiv : n * (x.val + y.val) =
        n * ((x.val + y.val) % n) + n ^ 2 * ((x.val + y.val) / n) := by
      calc n * (x.val + y.val) = n * (n * ((x.val + y.val) / n) + (x.val + y.val) % n) :=
            congrArg (n * ·) (Nat.div_add_mod (x.val + y.val) n).symm
        _ = n * ((x.val + y.val) % n) + n ^ 2 * ((x.val + y.val) / n) := by ring
    have hzero : ((n : ZMod (n ^ 2)) ^ 2) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hcast : ((n * (x.val + y.val) : ℕ) : ZMod (n ^ 2)) =
        ((n * ((x.val + y.val) % n) : ℕ) : ZMod (n ^ 2)) := by
      rw [hdiv]; push_cast; rw [hzero, zero_mul, add_zero]
    rw [← hcast]; push_cast; ring

private theorem hadamardScaleZMod_injective (n m : ℕ) [NeZero n] (hm : m = n ^ 2) :
    Function.Injective (hadamardScaleZMod n m hm) := by
  subst hm; rw [injective_iff_map_eq_zero]; intro x hx
  change ((n * x.val : ℕ) : ZMod (n ^ 2)) = 0 at hx; rw [ZMod.natCast_eq_zero_iff, sq] at hx
  exact ZMod.val_injective n (by
    simpa using Nat.eq_zero_of_dvd_of_lt ((Nat.mul_dvd_mul_iff_left (NeZero.pos n)).mp hx)
      (ZMod.val_lt x))

/-- Appendix C Hadamard-scaled CFT-to-code homomorphism
`foldedBulk β.toModule →+ AbelianPauli (sqDims β)` sending
`(p, q) ↦ (n * (q - p), n * L p)`. -/
noncomputable def nonSelfDualCodeMap (β : MTCDecomposition) :
    foldedBulk β.toModule →+ AbelianPauli (sqDims β) where
  toFun pq :=
    let αγ := foldedCodeEquiv β pq
    (fun j ↦ ((β.quditDims j * (αγ.1 j).val : ℕ) : ZMod (sqDims β j)),
     fun j ↦ ((β.quditDims j * (αγ.2 j).val : ℕ) : ZMod (sqDims β j)))
  map_zero' := Prod.ext
    (funext fun j ↦ by dsimp only; rw [map_zero, Prod.fst_zero, Pi.zero_apply, ZMod.val_zero,
      mul_zero, Nat.cast_zero]; rfl)
    (funext fun j ↦ by dsimp only; rw [map_zero, Prod.snd_zero, Pi.zero_apply, ZMod.val_zero,
      mul_zero, Nat.cast_zero]; rfl)
  map_add' x y := by
    dsimp only; rw [map_add (foldedCodeEquiv β)]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
      exact (hadamardScaleZMod (β.quditDims j) (sqDims β j) (sqDims_apply β j)).map_add _ _

theorem nonSelfDualCodeMap_def (β : MTCDecomposition) :
    (nonSelfDualCodeMap β : foldedBulk β.toModule → AbelianPauli (sqDims β)) = fun pq ↦
      let αγ := foldedCodeEquiv β pq
      (fun j ↦ ((β.quditDims j * (αγ.1 j).val : ℕ) : ZMod (sqDims β j)),
       fun j ↦ ((β.quditDims j * (αγ.2 j).val : ℕ) : ZMod (sqDims β j))) := by rfl

@[simp] theorem nonSelfDualCodeMap_apply (β : MTCDecomposition) (pq : foldedBulk β.toModule) :
    nonSelfDualCodeMap β pq =
      (fun j ↦ ((β.quditDims j * ((foldedCodeEquiv β pq).1 j).val : ℕ) : ZMod (sqDims β j)),
       fun j ↦ ((β.quditDims j * ((foldedCodeEquiv β pq).2 j).val : ℕ) :
         ZMod (sqDims β j))) := by rfl

theorem nonSelfDualCodeMap_injective (β : MTCDecomposition) :
    Function.Injective (nonSelfDualCodeMap β) := fun u v h ↦ by
  apply (foldedCodeEquiv β).injective
  have h1 : ∀ j, hadamardScaleZMod (β.quditDims j) (sqDims β j) (sqDims_apply β j)
      ((foldedCodeEquiv β u).1 j) =
      hadamardScaleZMod (β.quditDims j) (sqDims β j) (sqDims_apply β j)
        ((foldedCodeEquiv β v).1 j) := fun j ↦ congrFun (congrArg Prod.fst h) j
  have h2 : ∀ j, hadamardScaleZMod (β.quditDims j) (sqDims β j) (sqDims_apply β j)
      ((foldedCodeEquiv β u).2 j) =
      hadamardScaleZMod (β.quditDims j) (sqDims β j) (sqDims_apply β j)
        ((foldedCodeEquiv β v).2 j) := fun j ↦ congrFun (congrArg Prod.snd h) j
  exact Prod.ext
    (funext fun j ↦ hadamardScaleZMod_injective (β.quditDims j) (sqDims β j)
      (sqDims_apply β j) (h1 j))
    (funext fun j ↦ hadamardScaleZMod_injective (β.quditDims j) (sqDims β j)
      (sqDims_apply β j) (h2 j))

/-- **Appendix C Commutation Cancellation (Eqs 2055–2059)**: all elements in the image of
`nonSelfDualCodeMap β` have vanishing symplectic pairing. -/
theorem symplecticPairing_nonSelfDualCodeMap_eq_zero (β : MTCDecomposition)
    (u v : foldedBulk β.toModule) :
    symplecticPairing (sqDims β) (nonSelfDualCodeMap β u) (nonSelfDualCodeMap β v) = 0 := by
  rw [symplecticPairing_apply, nonSelfDualCodeMap_apply, nonSelfDualCodeMap_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hmul : ∀ a b : ℕ, ((β.quditDims j * a : ℕ) : ZMod (sqDims β j)) *
      ((β.quditDims j * b : ℕ) : ZMod (sqDims β j)) = 0 := fun a b ↦ by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, sqDims_apply]; exact ⟨a * b, by ring⟩
  rw [hmul, hmul, sub_self, map_zero]

theorem isSymplecticIsotropic_nonSelfDualCodeSubgroup (β : MTCDecomposition)
    (L : AddSubgroup (foldedBulk β.toModule)) :
    IsSymplecticIsotropic (sqDims β) (L.map (nonSelfDualCodeMap β)) := by
  rw [isSymplecticIsotropic_def]; rintro _ ⟨u, _, rfl⟩ _ ⟨v, _, rfl⟩
  exact symplecticPairing_nonSelfDualCodeMap_eq_zero β u v

/-- Dimension of the Appendix C code subspace for any Lagrangian $L \le A \times \overline{A}$. -/
theorem finrank_codeSubspace_nonSelfDualCode (β : MTCDecomposition)
    {L : AddSubgroup (foldedBulk β.toModule)} (hL : (foldedBulk β.toModule).IsLagrangian L)
    {S : Subgroup (pauliGroup (sqDims β))} (hS : IsStabilizerSubgroup (sqDims β) S)
    (hSab : stabilizerAbelianSubgroup (sqDims β) S = L.map (nonSelfDualCodeMap β)) :
    Module.finrank ℂ (codeSubspace (sqDims β) S) = ∏ j : β.quditIdx, β.quditDims j := by
  have hLsq : Nat.card L ^ 2 = Nat.card β.toModule ^ 2 := by
    have h := FiniteBilinearModule.IsLagrangian.card_sq _ hL.toFiniteBilinearModule
      ((isNondegenerate_foldedBulk β.toModule).mpr β.isNondegenerate)
    change Nat.card L ^ 2 = Nat.card (β.toModule × β.toModule) at h
    rwa [Nat.card_prod, ← sq] at h
  have hLcard : Nat.card L = ∏ j : β.quditIdx, β.quditDims j :=
    ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hLsq).trans β.natCard_toModule
  have hScard : Nat.card S = ∏ j : β.quditIdx, β.quditDims j := by
    rw [hS.natCard_eq, hSab,
      Nat.card_congr (L.equivMapOfInjective (nonSelfDualCodeMap β)
        (nonSelfDualCodeMap_injective β)).toEquiv |>.symm, hLcard]
  rw [finrank_codeSubspace (sqDims β) hS, hScard,
    show ∏ j : β.quditIdx, sqDims β j = (∏ j : β.quditIdx, β.quditDims j) ^ 2 by
      simp_rw [sqDims_apply, Finset.prod_pow],
    sq, Nat.mul_div_cancel _ (Finset.prod_pos fun j _ ↦ NeZero.pos (β.quditDims j))]

theorem not_isSelfDualStabilizer_nonSelfDualCode (β : MTCDecomposition)
    (hcard : 1 < Nat.card β.toModule)
    {L : AddSubgroup (foldedBulk β.toModule)} (hL : (foldedBulk β.toModule).IsLagrangian L)
    {S : Subgroup (pauliGroup (sqDims β))} (hS : IsStabilizerSubgroup (sqDims β) S)
    (hSab : stabilizerAbelianSubgroup (sqDims β) S = L.map (nonSelfDualCodeMap β)) :
    ¬ IsSelfDualStabilizer (sqDims β) S := fun hSD ↦ by
  have hrk := ((isSelfDualStabilizer_def (sqDims β) S).mp hSD).2
  rw [finrank_codeSubspace_nonSelfDualCode β hL hS hSab, ← β.natCard_toModule] at hrk; omega

/-- Every Lagrangian $L$ of `foldedBulk β.toModule` lifts under `nonSelfDualCodeMap β` to a
stabilizer subgroup on `sqDims β` with code-subspace dimension `∏ j, β.quditDims j`. -/
theorem exists_stabilizerSubgroup_nonSelfDualCode (β : MTCDecomposition)
    {L : AddSubgroup (foldedBulk β.toModule)} (hL : (foldedBulk β.toModule).IsLagrangian L) :
    ∃ S : Subgroup (pauliGroup (sqDims β)),
      IsStabilizerSubgroup (sqDims β) S ∧
        stabilizerAbelianSubgroup (sqDims β) S = L.map (nonSelfDualCodeMap β) ∧
        Module.finrank ℂ (codeSubspace (sqDims β) S) = ∏ j : β.quditIdx, β.quditDims j := by
  obtain ⟨S, hS, hSab⟩ := exists_stabilizerSubgroup_lift (sqDims β)
    (L.map (nonSelfDualCodeMap β)) (isSymplecticIsotropic_nonSelfDualCodeSubgroup β L)
  exact ⟨S, hS, hSab, finrank_codeSubspace_nonSelfDualCode β hL hS hSab⟩

/-- Graph on all isotropic (not necessarily self-dual) stabilizer subgroups of `AbelianPauli d`.
-/
def isotropicCodeGraph {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    SimpleGraph {W : AddSubgroup (AbelianPauli d) // IsSymplecticIsotropic d W} where
  Adj W₁ W₂ := W₁ ≠ W₂ ∧ 1 < Nat.card ↥(W₁.1 ⊓ W₂.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inf_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem isotropicCodeGraph_def {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    isotropicCodeGraph d =
      { Adj := fun W₁ W₂ ↦ W₁ ≠ W₂ ∧ 1 < Nat.card ↥(W₁.1 ⊓ W₂.1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [inf_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp] theorem isotropicCodeGraph_adj {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (W₁ W₂ : {W : AddSubgroup (AbelianPauli d) // IsSymplecticIsotropic d W}) :
    (isotropicCodeGraph d).Adj W₁ W₂ ↔ W₁ ≠ W₂ ∧ 1 < Nat.card ↥(W₁.1 ⊓ W₂.1) := by rfl

/-- Intersection subgroup `W₁.1 ⊓ W₂.1` attached to an edge of `isotropicCodeGraph d`. -/
def isotropicCodeEdgeLabel {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (W₁ W₂ : {W : AddSubgroup (AbelianPauli d) // IsSymplecticIsotropic d W}) :
    AddSubgroup (AbelianPauli d) := W₁.1 ⊓ W₂.1

theorem isotropicCodeEdgeLabel_def {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    isotropicCodeEdgeLabel (d := d) = fun W₁ W₂ ↦ W₁.1 ⊓ W₂.1 := by rfl

@[simp] theorem isotropicCodeEdgeLabel_apply {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (W₁ W₂ : {W : AddSubgroup (AbelianPauli d) // IsSymplecticIsotropic d W}) :
    isotropicCodeEdgeLabel W₁ W₂ = W₁.1 ⊓ W₂.1 := by rfl

theorem isotropicCodeEdgeLabel_symm {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (W₁ W₂ : {W : AddSubgroup (AbelianPauli d) // IsSymplecticIsotropic d W}) :
    isotropicCodeEdgeLabel W₁ W₂ = isotropicCodeEdgeLabel W₂ W₁ := inf_comm _ _

/-- Vertex map sending each Lagrangian of `foldedBulk β.toModule` into `isotropicCodeGraph`. -/
noncomputable def nonSelfDualGraphVertex (β : MTCDecomposition)
    (L : {L : AddSubgroup (foldedBulk β.toModule) // (foldedBulk β.toModule).IsLagrangian L}) :
    {W : AddSubgroup (AbelianPauli (sqDims β)) // IsSymplecticIsotropic (sqDims β) W} :=
  ⟨L.1.map (nonSelfDualCodeMap β), isSymplecticIsotropic_nonSelfDualCodeSubgroup β L.1⟩

@[simp] theorem nonSelfDualGraphVertex_coe (β : MTCDecomposition)
    (L : {L : AddSubgroup (foldedBulk β.toModule) // (foldedBulk β.toModule).IsLagrangian L}) :
    (nonSelfDualGraphVertex β L).1 = L.1.map (nonSelfDualCodeMap β) := by rfl

theorem nonSelfDualGraphVertex_injective (β : MTCDecomposition) :
    Function.Injective (nonSelfDualGraphVertex β) := fun _ _ h ↦
  Subtype.ext (AddSubgroup.map_injective (nonSelfDualCodeMap_injective β) (congrArg Subtype.val h))

/-- **Appendix C Full Orbifold-Graph Embedding**: `nonSelfDualCodeMap β` embeds the full
orbifold graph `orbifoldGraph β.toModule` into `isotropicCodeGraph (sqDims β)`. -/
noncomputable def nonSelfDualGraphEmbedding (β : MTCDecomposition) :
    orbifoldGraph β.toModule ↪g isotropicCodeGraph (sqDims β) where
  toFun := nonSelfDualGraphVertex β
  inj' := nonSelfDualGraphVertex_injective β
  map_rel_iff' := by
    intro L₁ L₂
    change (isotropicCodeGraph (sqDims β)).Adj
      (nonSelfDualGraphVertex β L₁) (nonSelfDualGraphVertex β L₂) ↔
      (orbifoldGraph β.toModule).Adj L₁ L₂
    rw [isotropicCodeGraph_adj, orbifoldGraph_adj_iff, nonSelfDualGraphVertex_coe,
      nonSelfDualGraphVertex_coe,
      ← AddSubgroup.map_inf L₁.1 L₂.1 (nonSelfDualCodeMap β) (nonSelfDualCodeMap_injective β),
      Nat.card_congr ((L₁.1 ⊓ L₂.1).equivMapOfInjective (nonSelfDualCodeMap β)
        (nonSelfDualCodeMap_injective β)).toEquiv |>.symm]
    exact ⟨fun ⟨hne, hc⟩ ↦ ⟨fun h ↦ hne (congrArg (nonSelfDualGraphVertex β) h), hc⟩,
      fun ⟨hne, hc⟩ ↦ ⟨fun h ↦ hne (nonSelfDualGraphVertex_injective β h), hc⟩⟩

@[simp] theorem nonSelfDualGraphEmbedding_apply (β : MTCDecomposition)
    (L : {L : AddSubgroup (foldedBulk β.toModule) // (foldedBulk β.toModule).IsLagrangian L}) :
    nonSelfDualGraphEmbedding β L = nonSelfDualGraphVertex β L := by rfl

/-- Edge-label isomorphism for `nonSelfDualGraphEmbedding β`. -/
noncomputable def nonSelfDualEdgeLabelEquiv (β : MTCDecomposition)
    (L₁ L₂ : {L : AddSubgroup (foldedBulk β.toModule) //
      (foldedBulk β.toModule).IsLagrangian L}) :
    orbifoldEdgeLabel L₁ L₂ ≃+
      isotropicCodeEdgeLabel (nonSelfDualGraphEmbedding β L₁) (nonSelfDualGraphEmbedding β L₂) :=
  (AddEquiv.addSubgroupCongr (orbifoldEdgeLabel_apply L₁ L₂)).trans
    (((L₁.1 ⊓ L₂.1).equivMapOfInjective (nonSelfDualCodeMap β)
      (nonSelfDualCodeMap_injective β)).trans
      (AddEquiv.addSubgroupCongr
        ((AddSubgroup.map_inf L₁.1 L₂.1 (nonSelfDualCodeMap β)
          (nonSelfDualCodeMap_injective β)).trans
          (isotropicCodeEdgeLabel_apply
            (nonSelfDualGraphEmbedding β L₁) (nonSelfDualGraphEmbedding β L₂)).symm)))

end Papers.arxiv_2311_13680
