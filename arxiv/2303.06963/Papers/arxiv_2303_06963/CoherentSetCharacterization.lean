module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.CabrerMundici

/-!
# Section 5.1 (Part 1): Coherent-Set Homomorphism Duality and `ℤ`-Retract Characterization

Formalizes the first part of Section 5.1 of Flaminio and Ugolini (*Encoding de Finetti's
coherence within Łukasiewicz logic and MV-algebras*, `arXiv:2303.06963`):
- Canonical event-list coherent sets `eventsCoherentSet` and `eventsCoherentSetCube`, their
  invariance under variable-context extensions, and duplicate-free realization of arbitrary
  event tuples (`exists_events_nodup_mvEquiv`).
- Bijection `propoHomoCohe` (and `propoHomoCoheEvents`) between `MVHom (Free(ℰ)/𝒞_ℰ) [0, 1]`
  and coherent books on `ℰ`.
- Separation of closed cube subsets by `polyFilter` (`closed_eq_of_polyFilter_eq`).
- Open-interval counterexample `propZRet_counterexample_openUnitInterval` on `(0, 1) ⊆ [0, 1]^1`
  and the repaired three-way equivalence `propZRet_repaired` between coherent sets, `ℤ`-retracts,
  and projectivity of `Free(k) / C` for closed convex `C ⊆ [0, 1]^k`.

## Main declarations

- `Papers.arxiv_2303_06963.eventsVars`, `Papers.arxiv_2303_06963.eventsTuple`
- `Papers.arxiv_2303_06963.eventsCoherentSet`, `Papers.arxiv_2303_06963.eventsCoherentSetCube`
- `Papers.arxiv_2303_06963.exists_events_nodup_mvEquiv`
- `Papers.arxiv_2303_06963.propoHomoCohe`, `Papers.arxiv_2303_06963.propoHomoCoheEvents`
- `Papers.arxiv_2303_06963.closed_eq_of_polyFilter_eq`
- `Papers.arxiv_2303_06963.propZRet_counterexample_openUnitInterval`
- `Papers.arxiv_2303_06963.propZRet_repaired`

## Source correspondence

- Proposition 5.1 (, `main.tex:815-820`) — `propoHomoCohe`,
  `propoHomoCoheEvents`
- Theorem 5.3 (, `main.tex:852-884`) and  (`main.tex:876-878`) —
  `propZRet_repaired`, `propZRet_coherent_iff_isZRetract`,
  `propZRet_isZRetract_iff_isProjectiveMV`, `propZRet_coherent_iff_isProjectiveMV`
- Section 5.1 generator isomorphism (`main.tex:886`) — `exists_events_nodup_mvEquiv`

## Formalization Notes

- Item 2 of `README.md#formalization-notes` (`main.tex:852-860`, Theorem 5.3
  ): the compiled statement omits `IsClosed C` on a convex subset `C ⊆ [0, 1]^k`.
  For `k = 1`, the open interval `(0, 1) ⊆ [0, 1]^1` is convex and dense in `[0, 1]^1`, so
  `Free(1)/(0, 1)` is projective while `(0, 1)` is neither a `ℤ`-retract nor a coherent set
  (`propZRet_counterexample_openUnitInterval`). Assuming `IsClosed C` restores the three-way
  equivalence (`propZRet_repaired`).
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section EventsCoherentSet

open McNaughton

/-- Variable list canonically associated to a finite event list `es : List EventForm`. -/
def eventsVars (es : List EventForm) : List ℕ :=
  sortedVars (es.toFinset.biUnion eventVars)

@[simp] theorem mem_eventsVars {es : List EventForm} {k : ℕ} :
    k ∈ eventsVars es ↔ ∃ φ ∈ es, k ∈ eventVars φ := by
  simp [eventsVars, mem_sortedVars]

/-- Tuple of `Free(eventsVars es)` elements interpreting a finite list of events `es`. -/
noncomputable def eventsTuple (es : List EventForm) :
    Fin es.length → MVAlgebra.FreeMVAlgebra (Fin (eventsVars es).length) :=
  fun i ↦ freeOfEvent (eventsVars es) (es.get i)

/-- Canonical coherent set `𝒞_ℰ ⊆ [0, 1]^k` in `Fin es.length → ℝ` of `es : List EventForm`. -/
noncomputable def eventsCoherentSet (es : List EventForm) : Set (Fin es.length → ℝ) :=
  coherentSet (eventsTuple es)

/-- Canonical unit-cube coherent set `𝒞_ℰ ⊆ [0, 1]^k` of `es : List EventForm`. -/
noncomputable def eventsCoherentSetCube (es : List EventForm) :
    Set (Fin es.length → unitInterval) :=
  coherentSetCube (eventsTuple es)

/-- Definitional unfolding of `eventsCoherentSetCube`. -/
theorem eventsCoherentSetCube_def (es : List EventForm) :
    eventsCoherentSetCube es = coherentSetCube (eventsTuple es) := rfl

private lemma freeOfEvent_evalCube_eq_eval {vs : List ℕ} (φ : EventForm)
    (v : Fin vs.length → unitInterval) :
    MVAlgebra.FreeMVAlgebra.evalCube (freeOfEvent vs φ) v =
      φ.eval fun k ↦ if h : k ∈ vs then v ⟨vs.idxOf k, List.idxOf_lt_length_iff.mpr h⟩
        else MVAlgebra.mvZero := by
  change MVAlgebra.FreeMVAlgebra.eval (φ.eval (varInFree vs)) v = _
  rw [MVAlgebra.FreeMVAlgebra.eval_def]
  induction φ with
  | var k =>
    change (MVAlgebra.FreeMVAlgebra.lift v)
      (dite (k ∈ vs) (fun h ↦ MVAlgebra.FreeMVAlgebra.var ⟨vs.idxOf k,
        List.idxOf_lt_length_iff.mpr h⟩) (fun _ ↦ MVAlgebra.mvZero)) = _
    split_ifs with h <;> simp [h]
  | zero => rfl
  | neg _ ih => simp only [MVTerm.eval_neg, MVHom.map_mvNeg, ih]
  | add _ _ ih1 ih2 => simp only [MVTerm.eval_add, MVHom.map_mvAdd, ih1, ih2]

private lemma eval_eq_of_eqOn_eventVars {φ : EventForm} {ρ₁ ρ₂ : ℕ → unitInterval}
    (h : ∀ k ∈ eventVars φ, ρ₁ k = ρ₂ k) : φ.eval ρ₁ = φ.eval ρ₂ := by
  induction φ with
  | var k => exact h k (mem_eventVars_var k)
  | zero => rfl
  | neg _ ih =>
    simp only [MVTerm.eval_neg]
    exact congrArg MVAlgebra.mvNeg (ih fun k hk ↦ h k (by simpa using hk))
  | add _ _ ih1 ih2 =>
    simp only [MVTerm.eval_add]
    exact congrArg₂ MVAlgebra.mvAdd
      (ih1 fun k hk ↦ h k (by simp [eventVars_add, hk]))
      (ih2 fun k hk ↦ h k (by simp [eventVars_add, hk]))

private lemma range_tupleEvalCube_freeOfEvent_eq (es : List EventForm) {vs : List ℕ}
    (hvs : ∀ φ ∈ es, ∀ k ∈ eventVars φ, k ∈ vs) :
    Set.range (tupleEvalCube (fun i : Fin es.length ↦ freeOfEvent vs (es.get i))) =
      Set.range fun ρ : ℕ → unitInterval ↦
        fun i : Fin es.length ↦ (((es.get i).eval ρ : unitInterval) : ℝ) := by
  ext p; constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun k ↦ if h : k ∈ vs then v ⟨vs.idxOf k, List.idxOf_lt_length_iff.mpr h⟩
      else MVAlgebra.mvZero, funext fun i ↦ ?_⟩
    change ((MVTerm.eval _ (es.get i) : unitInterval) : ℝ) =
      ((MVAlgebra.FreeMVAlgebra.evalCube (freeOfEvent vs (es.get i)) v : unitInterval) : ℝ)
    rw [freeOfEvent_evalCube_eq_eval]
  · rintro ⟨ρ, rfl⟩
    refine ⟨fun j ↦ ρ (vs.get j), funext fun i ↦ ?_⟩
    change ((MVAlgebra.FreeMVAlgebra.evalCube (freeOfEvent vs (es.get i))
      (fun j ↦ ρ (vs.get j)) : unitInterval) : ℝ) =
        ((MVTerm.eval ρ (es.get i) : unitInterval) : ℝ)
    rw [freeOfEvent_evalCube_eq_eval]
    congr 1
    refine eval_eq_of_eqOn_eventVars fun k hk ↦ ?_
    have hk_vs : k ∈ vs := hvs (es.get i) (List.get_mem _ _) k hk
    simp only [hk_vs, ↓reduceDIte, List.get_eq_getElem, List.getElem_idxOf]

/-- Independence of `eventsCoherentSet es` from any variable list `vs` covering `es`. -/
theorem coherentSet_freeOfEvent_eq (es : List EventForm) {vs : List ℕ}
    (hvs : ∀ φ ∈ es, ∀ k ∈ eventVars φ, k ∈ vs) :
    coherentSet (fun i : Fin es.length ↦ freeOfEvent vs (es.get i)) = eventsCoherentSet es := by
  change imagePolytope _ = imagePolytope _
  change convexHull ℝ (Set.range (tupleEvalCube (fun i ↦ freeOfEvent vs (es.get i)))) =
    convexHull ℝ (Set.range (tupleEvalCube (fun i ↦ freeOfEvent (eventsVars es) (es.get i))))
  rw [range_tupleEvalCube_freeOfEvent_eq es hvs, range_tupleEvalCube_freeOfEvent_eq es
    fun φ hφ k hk ↦ mem_eventsVars.mpr ⟨φ, hφ, hk⟩]

/-- Cube version: independence of `eventsCoherentSetCube es` from the covering variable list `vs`.
-/
theorem coherentSetCube_freeOfEvent_eq (es : List EventForm) {vs : List ℕ}
    (hvs : ∀ φ ∈ es, ∀ k ∈ eventVars φ, k ∈ vs) :
    coherentSetCube (fun i : Fin es.length ↦ freeOfEvent vs (es.get i)) =
      eventsCoherentSetCube es := by
  ext β; simp only [mem_coherentSetCube_iff, coherentSet_freeOfEvent_eq es hvs]; rfl

/-- `eventsCoherentSetCube es` is a rational polytope in `[0, 1]^{|es|}`. -/
theorem isRationalPolytopeCube_eventsCoherentSetCube (es : List EventForm) :
    IsRationalPolytopeCube es.length (eventsCoherentSetCube es) :=
  (isRationalPolytopeCube_coherentSetCube (eventsTuple es)).1

/-- `eventsCoherentSetCube es` is a rational polyhedron in `[0, 1]^{|es|}`. -/
theorem isRationalPolyhedronCube_eventsCoherentSetCube (es : List EventForm) :
    IsRationalPolyhedronCube es.length (eventsCoherentSetCube es) :=
  (isRationalPolytopeCube_eventsCoherentSetCube es).isRationalPolyhedronCube

/-- `eventsCoherentSetCube es` is a coherent set in `[0, 1]^{|es|}`. -/
theorem isCoherentSetCube_eventsCoherentSetCube (es : List EventForm) :
    IsCoherentSetCube (eventsCoherentSetCube es) :=
  ⟨_, eventsTuple es, rfl⟩

private def zeroTower : ℕ → EventForm
  | 0 => .zero
  | n + 1 => .add .zero (zeroTower n)

private lemma zeroTower_inj : Function.Injective zeroTower := by
  intro a b h
  induction a generalizing b with
  | zero => cases b with | zero => rfl | succ _ => simp [zeroTower] at h
  | succ _ ih =>
    cases b with
    | zero => simp [zeroTower] at h
    | succ _ =>
      simp only [zeroTower, MVTerm.add.injEq, true_and] at h
      exact congrArg Nat.succ (ih h)

private lemma eval_zeroTower {A : Type*} [MVAlgebra A] (m : ℕ) (v : ℕ → A) :
    (zeroTower m).eval v = MVAlgebra.mvZero := by
  induction m with
  | zero => rfl
  | succ _ ih => simp only [zeroTower, MVTerm.eval_add, MVTerm.eval_zero, ih, MVAlgebra.mvAdd_zero]

/-- Any `f : Fin k → Free(n)` can be realized up to coordinate cast as `eventsCoherentSetCube es`
for a duplicate-free event list `es` of length `k`. -/
theorem exists_events_nodup_coherentSetCube_eq {n k : ℕ}
    (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    ∃ (es : List EventForm) (hl : es.length = k),
      es.Nodup ∧
        (fun β : Fin k → unitInterval ↦ β ∘ Fin.cast hl) ⁻¹' eventsCoherentSetCube es =
          coherentSetCube f := by
  classical
  choose t ht using fun i : Fin k ↦ MVAlgebra.FreeMVAlgebra.mk_surjective (Fin n) (f i)
  let g : Fin k → EventForm := fun i ↦ .add (zeroTower i.1) ((t i).map Fin.val)
  let es : List EventForm := List.ofFn g
  have hlen : es.length = k := List.length_ofFn
  have hnd : es.Nodup := List.nodup_ofFn.mpr fun i j hij ↦ by
    simp only [g, MVTerm.add.injEq] at hij; exact Fin.ext (zeroTower_inj hij.1)
  have hrange : Set.range (fun ρ : ℕ → unitInterval ↦
      fun j : Fin es.length ↦ (((es.get j).eval ρ : unitInterval) : ℝ)) =
      (fun p : Fin k → ℝ ↦ p ∘ Fin.cast hlen) '' Set.range (tupleEvalCube f) := by
    have hev (ρ : ℕ → unitInterval) (i : Fin k) :
        (es.get (Fin.cast hlen.symm i)).eval ρ =
          MVAlgebra.FreeMVAlgebra.evalCube (f i) fun j : Fin n ↦ ρ j.1 := by
      have hget : es.get (Fin.cast hlen.symm i) = g i := by simp [es]
      rw [hget]
      dsimp only [g]
      rw [MVTerm.eval_add, eval_zeroTower, MVAlgebra.zero_mvAdd, MVTerm.eval_map,
        ← ht i, MVAlgebra.FreeMVAlgebra.evalCube_mk]; rfl
    ext q; constructor
    · rintro ⟨ρ, rfl⟩
      refine ⟨tupleEvalCube f (fun j : Fin n ↦ ρ j.1), ⟨_, rfl⟩, funext fun j ↦ ?_⟩
      change (((f (Fin.cast hlen j)).evalCube _ : unitInterval) : ℝ) =
        (((es.get j).eval ρ : unitInterval) : ℝ)
      rw [← hev ρ (Fin.cast hlen j)]; simp
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      let ρ : ℕ → unitInterval := fun m ↦ if h : m < n then v ⟨m, h⟩ else MVAlgebra.mvZero
      refine ⟨ρ, funext fun j ↦ ?_⟩
      have hcast := hev ρ (Fin.cast hlen j)
      simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at hcast
      change ((MVTerm.eval ρ (es.get j) : unitInterval) : ℝ) =
        ((MVAlgebra.FreeMVAlgebra.evalCube (f (Fin.cast hlen j)) v : unitInterval) : ℝ)
      rw [hcast, show (fun m : Fin n ↦ ρ m.1) = v from funext fun m ↦ by simp [ρ, m.2]]
  have hco : eventsCoherentSet es =
      (fun p : Fin k → ℝ ↦ p ∘ Fin.cast hlen) '' coherentSet f := by
    change convexHull ℝ (Set.range (tupleEvalCube (eventsTuple es))) =
      (fun p : Fin k → ℝ ↦ p ∘ Fin.cast hlen) '' convexHull ℝ (Set.range (tupleEvalCube f))
    let π : (Fin k → ℝ) →ₗ[ℝ] (Fin es.length → ℝ) :=
      { toFun := fun p ↦ p ∘ Fin.cast hlen, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    change convexHull ℝ (Set.range (tupleEvalCube (eventsTuple es))) =
      π '' convexHull ℝ (Set.range (tupleEvalCube f))
    rw [π.image_convexHull]; congr 1
    exact (range_tupleEvalCube_freeOfEvent_eq es fun φ hφ x hx ↦
      mem_eventsVars.mpr ⟨φ, hφ, hx⟩).trans hrange
  refine ⟨es, hlen, hnd, ?_⟩
  ext β
  change (β ∘ Fin.cast hlen) ∈ eventsCoherentSetCube es ↔ β ∈ coherentSetCube f
  rw [eventsCoherentSetCube_def, mem_coherentSetCube_iff, mem_coherentSetCube_iff]
  change (fun i ↦ ((β ∘ Fin.cast hlen) i : ℝ)) ∈ eventsCoherentSet es ↔ _
  rw [hco]
  refine ⟨?_, fun hβ ↦ ⟨_, hβ, rfl⟩⟩
  rintro ⟨p, hp, hpeq⟩
  have hbp : (fun i ↦ (β i : ℝ)) = p := funext fun i ↦ by
    have := congrFun hpeq (Fin.cast hlen.symm i)
    simpa using this.symm
  exact hbp ▸ hp

/-- Any `f : Fin k → Free(n)` admits a duplicate-free event list `es` with
`Free(k)/𝒞_f ≃_MV Free(es)/𝒞_es`. -/
theorem exists_events_nodup_mvEquiv {n k : ℕ}
    (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    ∃ es : List EventForm, es.Nodup ∧
      Nonempty (MVEquiv (freeQuotient k (coherentSetCube f))
        (freeQuotient es.length (eventsCoherentSetCube es))) := by
  obtain ⟨es, hl, hnd, hset⟩ := exists_events_nodup_coherentSetCube_eq f
  let z : ZHomeomorph (coherentSetCube f) (eventsCoherentSetCube es) :=
    { toZMap := ⟨fun j ↦ McNaughtonFun.proj (Fin.cast hl j)⟩
      invZMap := ⟨fun i ↦ McNaughtonFun.proj (Fin.cast hl.symm i)⟩
      mapsTo := fun x hx ↦ by
        rw [← hset] at hx
        exact hx
      invMapsTo := fun y hy ↦ by
        rw [← hset]
        change ((fun i ↦ y (Fin.cast hl.symm i)) ∘ Fin.cast hl) ∈ eventsCoherentSetCube es
        simpa [Function.comp_def] using hy
      left_inv := fun x _ ↦ funext fun i ↦ by simp
      right_inv := fun y _ ↦ funext fun j ↦ by simp }
  exact ⟨es, hnd, ⟨MVAlgebra.FreeMVAlgebra.polyQuotientMVEquivOfZHomeomorph z⟩⟩

end EventsCoherentSet

section Proposition51AndPropZRet

open McNaughton

/-- For any finite tuple of events `f : Fin k → Free(n)`, homomorphisms `Free(k) / 𝒞_f → [0, 1]`
are in bijection with coherent books on `f`. -/
noncomputable def propoHomoCohe {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    MVHom (freeQuotient k (coherentSetCube f)) unitInterval ≃
      {β : Fin k → unitInterval // IsCoherentBook f β} :=
  (MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron
    (isRationalPolytopeCube_coherentSetCube f).1.isRationalPolyhedronCube).trans
    (Equiv.subtypeEquivRight fun β ↦ (isCoherentBook_iff_mem_coherentSetCube f β).symm)

@[simp] theorem propoHomoCohe_apply_val {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n))
    (h : MVHom (freeQuotient k (coherentSetCube f)) unitInterval) (i : Fin k) :
    (propoHomoCohe f h).1 i =
      h ((MVAlgebra.FreeMVAlgebra.polyFilter (coherentSetCube f)).quotientMk
        (MVAlgebra.FreeMVAlgebra.var i)) := rfl

@[simp] theorem propoHomoCohe_symm_apply_quotientMk {n k : ℕ}
    (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n))
    (β : {β : Fin k → unitInterval // IsCoherentBook f β})
    (g : MVAlgebra.FreeMVAlgebra (Fin k)) :
    (propoHomoCohe f).symm β
        ((MVAlgebra.FreeMVAlgebra.polyFilter (coherentSetCube f)).quotientMk g) =
      MVAlgebra.FreeMVAlgebra.evalCube g β.1 := rfl

/-- Homomorphisms `Free(es) / 𝒞_es → [0, 1]` correspond bijectively to points of
`eventsCoherentSetCube es`. -/
noncomputable def propoHomoCoheEvents (es : List EventForm) :
    MVHom (freeQuotient es.length (eventsCoherentSetCube es)) unitInterval ≃
      {β : Fin es.length → unitInterval // β ∈ eventsCoherentSetCube es} :=
  MVAlgebra.FreeMVAlgebra.homUnitIntervalEquivPolyhedron
    (isRationalPolyhedronCube_eventsCoherentSetCube es)

@[simp] theorem propoHomoCoheEvents_apply_val (es : List EventForm)
    (h : MVHom (freeQuotient es.length (eventsCoherentSetCube es)) unitInterval)
    (i : Fin es.length) :
    (propoHomoCoheEvents es h).1 i =
      h ((MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube es)).quotientMk
        (MVAlgebra.FreeMVAlgebra.var i)) := rfl

@[simp] theorem propoHomoCoheEvents_symm_apply_quotientMk (es : List EventForm)
    (β : {β : Fin es.length → unitInterval // β ∈ eventsCoherentSetCube es})
    (g : MVAlgebra.FreeMVAlgebra (Fin es.length)) :
    (propoHomoCoheEvents es).symm β
        ((MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube es)).quotientMk g) =
      MVAlgebra.FreeMVAlgebra.evalCube g β.1 := rfl

private lemma listMvSup_eq_mvOne_iff {l : List unitInterval} :
    l.foldr MVAlgebra.mvSup MVAlgebra.mvZero = MVAlgebra.mvOne ↔
      ∃ a ∈ l, a = MVAlgebra.mvOne := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, List.not_mem_nil, false_and, exists_false, iff_false]
    intro h
    have hc := congrArg Subtype.val h
    rw [coe_mvZero_icc, coe_mvOne_icc] at hc
    exact zero_ne_one hc
  | cons a l ih =>
    rw [List.foldr_cons]
    have hsup : MVAlgebra.mvSup a (l.foldr MVAlgebra.mvSup MVAlgebra.mvZero) = MVAlgebra.mvOne ↔
        a = MVAlgebra.mvOne ∨ l.foldr MVAlgebra.mvSup MVAlgebra.mvZero = MVAlgebra.mvOne := by
      constructor
      · intro h
        have hc := congrArg Subtype.val h
        rw [coe_mvSup_icc, coe_mvOne_icc, max_eq_iff] at hc
        rcases hc with ⟨ha, _⟩ | ⟨hb, _⟩
        · exact Or.inl (Subtype.ext (ha.trans coe_mvOne_icc.symm))
        · exact Or.inr (Subtype.ext (hb.trans coe_mvOne_icc.symm))
      · rintro (h | h) <;> rw [h]
        · exact MVAlgebra.mvLe_antisymm (MVAlgebra.mvLe_one _) (MVAlgebra.mvLe_mvSup_left _ _)
        · exact MVAlgebra.mvLe_antisymm (MVAlgebra.mvLe_one _) (MVAlgebra.mvLe_mvSup_right _ _)
    simp only [hsup, ih, List.mem_cons, exists_eq_or_imp]

private lemma listMvSup_mcNaughton_apply {k : ℕ} (hFun : Fin k → McNaughtonFun k)
    (l : List (Fin k)) (x : Fin k → unitInterval) :
    (l.foldr (fun i acc ↦ MVAlgebra.mvSup (hFun i) acc) MVAlgebra.mvZero) x =
      (l.map fun i ↦ hFun i x).foldr MVAlgebra.mvSup MVAlgebra.mvZero := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.foldr_cons, List.map_cons, List.foldr_cons, McNaughtonFun.mvSup_apply, ih]

/-- Separation by `polyFilter C`: if `C : Set (Fin k → unitInterval)` is closed and `x ∉ C`,
there exists `F : FreeMVAlgebra (Fin k)` equal to `1` on `C` and `< 1` at `x`. -/
theorem exists_freeMV_mem_polyFilter_not_mem_oneset_of_isClosed {k : ℕ}
    {C : Set (Fin k → unitInterval)} (hcl : IsClosed C) {x : Fin k → unitInterval} (hx : x ∉ C) :
    ∃ F : MVAlgebra.FreeMVAlgebra (Fin k),
      F ∈ MVAlgebra.FreeMVAlgebra.polyFilter C ∧ x ∉ F.oneset := by
  classical
  by_cases hk : k = 0
  · subst hk
    have hC_empty : C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      hx (Subsingleton.elim y x ▸ hy)
    refine ⟨MVAlgebra.mvZero, ?_, by simp⟩
    rw [hC_empty, MVAlgebra.FreeMVAlgebra.polyFilter_empty]
    exact MVAlgebra.Filter.mem_top _
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl x hx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    let M : ℕ := 4 * (N + 1)
    let a : Fin k → ℤ := fun i ↦ ⌊(M : ℝ) * (x i : ℝ) + 1 / 2⌋
    have ha_bound (i : Fin k) : |(M : ℝ) * (x i : ℝ) - (a i : ℝ)| ≤ 1 / 2 := by
      dsimp only [a]
      exact abs_le.mpr ⟨by linarith [Int.floor_le ((M : ℝ) * (x i : ℝ) + 1 / 2)],
        by linarith [Int.lt_floor_add_one ((M : ℝ) * (x i : ℝ) + 1 / 2)]⟩
    let pForm (i : Fin k) : IntAffineForm k := ⟨-a i, fun j ↦ if j = i then (M : ℤ) else 0⟩
    let nForm (i : Fin k) : IntAffineForm k := ⟨a i, fun j ↦ if j = i then -(M : ℤ) else 0⟩
    have hpForm_eval (i : Fin k) (y : Fin k → ℝ) :
        (pForm i).evalReal y = (M : ℝ) * y i - (a i : ℝ) := by
      simp only [pForm, IntAffineForm.evalReal_def, Int.cast_neg]
      have hite : ∑ j : Fin k, ((if j = i then (M : ℤ) else 0 : ℤ) : ℝ) * y j =
          ∑ j : Fin k, if j = i then (M : ℝ) * y i else 0 := Finset.sum_congr rfl fun j _ ↦ by
        by_cases hji : j = i <;> simp [hji]
      rw [hite, Finset.sum_ite_eq']; simp; ring
    have hnForm_eval (i : Fin k) (y : Fin k → ℝ) :
        (nForm i).evalReal y = (a i : ℝ) - (M : ℝ) * y i := by
      simp only [nForm, IntAffineForm.evalReal_def]
      have hite : ∑ j : Fin k, ((if j = i then -(M : ℤ) else 0 : ℤ) : ℝ) * y j =
          ∑ j : Fin k, if j = i then -((M : ℝ) * y i) else 0 := Finset.sum_congr rfl fun j _ ↦ by
        by_cases hji : j = i <;> simp [hji]
      rw [hite, Finset.sum_ite_eq']; simp; ring
    let hFun (i : Fin k) : McNaughtonFun k :=
      MVAlgebra.mvSup (McNaughtonFun.ofSharp (pForm i)) (McNaughtonFun.ofSharp (nForm i))
    let F_mc : McNaughtonFun k :=
      (List.finRange k).foldr (fun i acc ↦ MVAlgebra.mvSup (hFun i) acc) MVAlgebra.mvZero
    obtain ⟨F, hF⟩ := MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_surjective k F_mc
    have hF_eval (y : Fin k → unitInterval) :
        MVAlgebra.FreeMVAlgebra.evalCube F y = MVAlgebra.mvOne ↔
          ∃ i : Fin k, hFun i y = MVAlgebra.mvOne := by
      rw [← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply, hF]
      simp [F_mc, listMvSup_mcNaughton_apply, listMvSup_eq_mvOne_iff, List.mem_finRange]
    have hhFun_iff (i : Fin k) (y : Fin k → unitInterval) :
        hFun i y = MVAlgebra.mvOne ↔ 1 ≤ |(M : ℝ) * (y i : ℝ) - (a i : ℝ)| := by
      have hsup : hFun i y = MVAlgebra.mvOne ↔
          McNaughtonFun.ofSharp (pForm i) y = MVAlgebra.mvOne ∨
            McNaughtonFun.ofSharp (nForm i) y = MVAlgebra.mvOne := by
        dsimp only [hFun]; rw [McNaughtonFun.mvSup_apply]; constructor
        · intro h
          have hc := congrArg Subtype.val h; rw [coe_mvSup_icc, coe_mvOne_icc, max_eq_iff] at hc
          rcases hc with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Or.inl (Subtype.ext (h1.trans coe_mvOne_icc.symm))
          · exact Or.inr (Subtype.ext (h2.trans coe_mvOne_icc.symm))
        · rintro (h1 | h2)
          · exact MVAlgebra.mvLe_antisymm (MVAlgebra.mvLe_one _)
              (h1 ▸ MVAlgebra.mvLe_mvSup_left _ _)
          · exact MVAlgebra.mvLe_antisymm (MVAlgebra.mvLe_one _)
              (h2 ▸ MVAlgebra.mvLe_mvSup_right _ _)
      have hsharp (g : IntAffineForm k) :
          McNaughtonFun.ofSharp g y = MVAlgebra.mvOne ↔ 1 ≤ g.evalReal fun j ↦ (y j : ℝ) := by
        rw [← Subtype.coe_inj, McNaughtonFun.coe_ofSharp_apply, coe_mvOne_icc,
          IntAffineForm.sharp_apply]
        constructor
        · intro h; rcases le_total (g.evalReal fun j ↦ (y j : ℝ)) 1 with hle | hge
          · rw [min_eq_right hle] at h
            rcases le_total 0 (g.evalReal fun j ↦ (y j : ℝ)) with h0 | h0
            · rw [max_eq_right h0] at h; linarith
            · rw [max_eq_left h0] at h; linarith
          · exact hge
        · intro hge; rw [min_eq_left hge, max_eq_right zero_le_one]
      rw [hsup, hsharp, hsharp, hpForm_eval, hnForm_eval]
      constructor
      · rintro (h1 | h1)
        · exact h1.trans (le_abs_self _)
        · exact h1.trans (by rw [← neg_sub]; exact neg_le_abs _)
      · intro h1; rcases le_total 0 ((M : ℝ) * (y i : ℝ) - (a i : ℝ)) with hnn | hnp
        · exact Or.inl (by rwa [abs_of_nonneg hnn] at h1)
        · exact Or.inr (by rw [abs_of_nonpos hnp] at h1; linarith)
    refine ⟨F, fun y hyC ↦ ?_, fun hx1 ↦ ?_⟩
    · rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff, hF_eval]
      have hdist : ∃ i : Fin k, r ≤ |(y i : ℝ) - (x i : ℝ)| := by
        by_contra hlt; push Not at hlt
        exact hball ((dist_pi_lt_iff hr).mpr fun i ↦
          by simpa [Subtype.dist_eq, Real.dist_eq] using hlt i) hyC
      obtain ⟨i, hi⟩ := hdist
      refine ⟨i, (hhFun_iff i y).mpr ?_⟩
      have h1 : (1 : ℝ) / ((N : ℝ) + 1) < |(y i : ℝ) - (x i : ℝ)| :=
        (by simpa using hN : (1 : ℝ) / ((N : ℝ) + 1) < r).trans_le hi
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hM1 : (4 : ℝ) < (M : ℝ) * |(y i : ℝ) - (x i : ℝ)| := by
        calc (4 : ℝ) = (M : ℝ) * (1 / ((N : ℝ) + 1)) := by
              simp only [M]; push_cast; field_simp
          _ < (M : ℝ) * |(y i : ℝ) - (x i : ℝ)| := mul_lt_mul_of_pos_left h1 hM_pos
      have hmul : (M : ℝ) * |(y i : ℝ) - (x i : ℝ)| =
          |(M : ℝ) * (y i : ℝ) - (M : ℝ) * (x i : ℝ)| := by
        calc (M : ℝ) * |(y i : ℝ) - (x i : ℝ)|
            = |(M : ℝ)| * |(y i : ℝ) - (x i : ℝ)| := by rw [abs_of_pos hM_pos]
          _ = |(M : ℝ) * ((y i : ℝ) - (x i : ℝ))| := (abs_mul _ _).symm
          _ = |(M : ℝ) * (y i : ℝ) - (M : ℝ) * (x i : ℝ)| := by rw [mul_sub]
      have htri := abs_sub_le ((M : ℝ) * (y i : ℝ)) ((a i : ℝ)) ((M : ℝ) * (x i : ℝ))
      rw [abs_sub_comm ((a i : ℝ)) ((M : ℝ) * (x i : ℝ))] at htri
      linarith [ha_bound i]
    · rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff, hF_eval] at hx1
      obtain ⟨i, hi⟩ := hx1; rw [hhFun_iff] at hi; linarith [ha_bound i]

/-- If `C, D : Set (Fin k → unitInterval)` are closed and `polyFilter C = polyFilter D`, then
`C = D`. -/
theorem closed_eq_of_polyFilter_eq {k : ℕ} {C D : Set (Fin k → unitInterval)}
    (hC : IsClosed C) (hD : IsClosed D)
    (hfilter : MVAlgebra.FreeMVAlgebra.polyFilter C = MVAlgebra.FreeMVAlgebra.polyFilter D) :
    C = D := by
  ext x; refine ⟨fun hxC ↦ ?_, fun hxD ↦ ?_⟩
  · by_contra hxD
    obtain ⟨F, hFD, hFx⟩ := exists_freeMV_mem_polyFilter_not_mem_oneset_of_isClosed hD hxD
    exact hFx ((hfilter ▸ hFD) hxC)
  · by_contra hxC
    obtain ⟨F, hFC, hFx⟩ := exists_freeMV_mem_polyFilter_not_mem_oneset_of_isClosed hC hxC
    exact hFx ((hfilter.symm ▸ hFC) hxD)

/-- The open unit interval `C = (0, 1) ⊆ [0, 1]^1` is convex and has projective quotient
`Free(1) / C ≃ Free(1)`, yet `C` is neither a `ℤ`-retract nor a coherent set because `C` is not
closed. -/
theorem propZRet_counterexample_openUnitInterval :
    let C : Set (Fin 1 → unitInterval) := {x | 0 < (x 0 : ℝ) ∧ (x 0 : ℝ) < 1}
    Convex ℝ (cubeToReal C) ∧
      MVAlgebra.IsProjectiveMV (freeQuotient 1 C) ∧
      ¬ IsZRetract C ∧
      ¬ IsCoherentSetCube C := by
  intro C
  have hconv : Convex ℝ (cubeToReal C) := by
    rintro _ ⟨x₁, ⟨hx₁0, hx₁1⟩, rfl⟩ _ ⟨x₂, ⟨hx₂0, hx₂1⟩, rfl⟩ a b ha hb hab
    let val : ℝ := a * (x₁ 0 : ℝ) + b * (x₂ 0 : ℝ)
    have h0 : 0 < val := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [val, ← ha0, hb1] using hx₂0
      · linarith [mul_pos ha_pos hx₁0, mul_nonneg hb (x₂ 0).2.1]
    have h1 : val < 1 := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · have hb1 : b = 1 := by linarith
        simpa [val, ← ha0, hb1] using hx₂1
      · rcases eq_or_lt_of_le hb with hb0 | hb_pos
        · have ha1 : a = 1 := by linarith
          simpa [val, ← hb0, ha1] using hx₁1
        · calc val = a * (x₁ 0 : ℝ) + b * (x₂ 0 : ℝ) := rfl
            _ < a * 1 + b * 1 := add_lt_add (mul_lt_mul_of_pos_left hx₁1 ha_pos)
                (mul_lt_mul_of_pos_left hx₂1 hb_pos)
            _ = 1 := by linarith
    refine ⟨fun _ ↦ ⟨val, h0.le, h1.le⟩, ⟨h0, h1⟩, funext fun i ↦ ?_⟩
    rw [Fin.fin_one_eq_zero i]; rfl
  have hdense : closure C = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true]; rw [Metric.mem_closure_iff]; intro ε hε
    let d := min (ε / 2) (1 / 4)
    have hd_pos : 0 < d := lt_min (half_pos hε) (by norm_num)
    have hd_le_half : d ≤ ε / 2 := min_le_left _ _
    have hd_le : d ≤ 1 / 4 := min_le_right _ _
    let t : ℝ := if (x 0 : ℝ) < d then d else if 1 - d < (x 0 : ℝ) then 1 - d else (x 0 : ℝ)
    have ht_pos : 0 < t := by
      dsimp only [t]
      split_ifs with h1 h2
      · exact hd_pos
      · linarith
      · exact lt_of_lt_of_le hd_pos (not_lt.mp h1)
    have ht_lt : t < 1 := by
      dsimp only [t]
      split_ifs with h1 h2
      · linarith
      · linarith
      · exact lt_of_le_of_lt (not_lt.mp h2) (sub_lt_self 1 hd_pos)
    refine ⟨fun _ ↦ ⟨t, ht_pos.le, ht_lt.le⟩, ⟨ht_pos, ht_lt⟩, ?_⟩
    rw [dist_pi_lt_iff hε]; intro i
    rw [Fin.fin_one_eq_zero i, Subtype.dist_eq, Real.dist_eq]
    change |(x 0 : ℝ) - t| < ε
    dsimp only [t]; split_ifs with h1 h2
    · rw [abs_sub_lt_iff]; constructor <;> linarith [(x 0).2.1]
    · rw [abs_sub_lt_iff]; constructor <;> linarith [(x 0).2.2]
    · simpa using hε
  have hfilter : MVAlgebra.FreeMVAlgebra.polyFilter C = ⊥ := by
    apply MVAlgebra.Filter.ext; intro f
    rw [MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff, MVAlgebra.Filter.mem_bot,
      MVAlgebra.FreeMVAlgebra.eq_iff_evalCube_eq]
    refine ⟨fun hf x ↦ ?_, fun h y _ ↦ by
      rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff, h, MVAlgebra.FreeMVAlgebra.evalCube_mvOne]⟩
    have hcont : Continuous (fun y : Fin 1 → unitInterval ↦ MVAlgebra.FreeMVAlgebra.evalCube f y) :=
      by simpa only [← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply] using
        (MVAlgebra.FreeMVAlgebra.toMcNaughtonFun 1 f).continuous
    have hcl_eq : IsClosed {y : Fin 1 → unitInterval |
        MVAlgebra.FreeMVAlgebra.evalCube f y = MVAlgebra.mvOne} :=
      isClosed_eq hcont continuous_const
    have hsub := closure_minimal hf hcl_eq
    rw [hdense] at hsub
    exact (hsub (Set.mem_univ x)).trans (MVAlgebra.FreeMVAlgebra.evalCube_mvOne x).symm
  have heqv : MVEquiv (freeQuotient 1 C) (MVAlgebra.FreeMVAlgebra (Fin 1)) := by
    let π := MVHom.id (MVAlgebra.FreeMVAlgebra (Fin 1))
    refine MVAlgebra.FreeMVAlgebra.quotientEquivOfSurjective π Function.surjective_id ?_
    rw [hfilter]; ext f; simp [π, MVAlgebra.Filter.mem_bot]
  have hproj : MVAlgebra.IsProjectiveMV (freeQuotient 1 C) :=
    (MVAlgebra.isProjectiveMV_congr heqv).mpr (MVAlgebra.isProjectiveMV_free (Fin 1))
  refine ⟨hconv, hproj, fun hret ↦ ?_, fun ⟨n, f, hC⟩ ↦ ?_⟩
  · have h0 : (0 : Fin 1 → unitInterval) ∈ C := by
      have := hret.isClosed.closure_eq; rw [hdense] at this; exact this ▸ Set.mem_univ 0
    exact lt_irrefl (0 : ℝ) h0.1
  · have h0 : (0 : Fin 1 → unitInterval) ∈ C := by
      have := (hC ▸ (isRationalPolytopeCube_coherentSetCube f).1.isClosed).closure_eq
      rw [hdense] at this; exact this ▸ Set.mem_univ 0
    exact lt_irrefl (0 : ℝ) h0.1

/-- For any closed convex subset `C ⊆ [0, 1]^k`, `IsCoherentSetCube C`, `IsZRetract C`, and
`IsProjectiveMV (Free(k) / C)` are equivalent. -/
theorem propZRet_repaired {k : ℕ} {C : Set (Fin k → unitInterval)}
    (hcl : IsClosed C) (hconv : Convex ℝ (cubeToReal C)) :
    List.TFAE [IsCoherentSetCube C, IsZRetract C, MVAlgebra.IsProjectiveMV (freeQuotient k C)] := by
  tfae_have 1 → 3 := by
    rintro ⟨n, f, hC⟩
    subst hC
    obtain ⟨hpoly, ⟨p, hp, hpBool⟩⟩ := isRationalPolytopeCube_coherentSetCube f
    exact thmCabMund2 hpoly.isRationalPolyhedronCube hp hpBool
      (hconv.starConvex (mem_cubeToReal_iff.mpr hp))
  tfae_have 3 → 2 := by
    intro hproj
    let π := (MVAlgebra.FreeMVAlgebra.polyFilter C).quotientMkHom
    obtain ⟨σ, hπσ⟩ := hproj.lift_univ (MVHom.id _) π
      (MVAlgebra.FreeMVAlgebra.polyFilter C).quotientMkHom_surjective
    let ψ : MVHom (MVAlgebra.FreeMVAlgebra (Fin k)) (MVAlgebra.FreeMVAlgebra (Fin k)) := σ.comp π
    let η : ZMap k k :=
      ⟨fun j ↦ MVAlgebra.FreeMVAlgebra.toMcNaughtonFun k (ψ (MVAlgebra.FreeMVAlgebra.var j))⟩
    have hψ_eval (f : MVAlgebra.FreeMVAlgebra (Fin k)) (x : Fin k → unitInterval) :
        MVAlgebra.FreeMVAlgebra.evalCube (ψ f) x = MVAlgebra.FreeMVAlgebra.evalCube f (η x) := by
      have hcomp : (MVAlgebra.FreeMVAlgebra.lift x).comp ψ = MVAlgebra.FreeMVAlgebra.lift (η x) :=
        MVAlgebra.FreeMVAlgebra.ext_hom fun j ↦ by
          rw [MVHom.comp_apply, MVAlgebra.FreeMVAlgebra.lift_var]
          change MVAlgebra.FreeMVAlgebra.evalCube (ψ (MVAlgebra.FreeMVAlgebra.var j)) x = η x j
          rw [← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply]; rfl
      simpa only [MVAlgebra.FreeMVAlgebra.evalCube_def, MVAlgebra.FreeMVAlgebra.eval_def,
        MVHom.comp_apply] using DFunLike.congr_fun hcomp f
    have hψ_idem (f : MVAlgebra.FreeMVAlgebra (Fin k)) : ψ (ψ f) = ψ f := by
      change σ ((π.comp σ) (π f)) = σ (π f); rw [hπσ, MVHom.id_apply]
    have hη_idem (x : Fin k → unitInterval) : η (η x) = η x := funext fun j ↦ by
      have h2 := hψ_eval (ψ (MVAlgebra.FreeMVAlgebra.var j)) x
      change MVAlgebra.FreeMVAlgebra.toMcNaughtonFun k (ψ (MVAlgebra.FreeMVAlgebra.var j)) (η x) =
        MVAlgebra.FreeMVAlgebra.toMcNaughtonFun k (ψ (MVAlgebra.FreeMVAlgebra.var j)) x
      rw [MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply,
        MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply, ← h2, hψ_idem]
    have hret : IsZRetract (Set.range η) := ⟨η, hη_idem, rfl⟩
    have hfilt : MVAlgebra.FreeMVAlgebra.polyFilter C =
        MVAlgebra.FreeMVAlgebra.polyFilter (Set.range η) := by
      rw [← (MVAlgebra.FreeMVAlgebra.polyFilter C).coker_quotientMkHom]
      ext f; rw [MVAlgebra.Filter.mem_coker, MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff]
      have hπψ : π f = MVAlgebra.mvOne ↔ ψ f = MVAlgebra.mvOne :=
        ⟨fun hf ↦ by change σ (π f) = MVAlgebra.mvOne; rw [hf, σ.map_mvOne], fun hf ↦ by
          have hpi : π (ψ f) = π f := by
            change (π.comp σ) (π f) = π f; rw [hπσ, MVHom.id_apply]
          rw [← hpi, hf, π.map_mvOne]⟩
      rw [hπψ, MVAlgebra.FreeMVAlgebra.eq_iff_evalCube_eq]
      simp only [MVAlgebra.FreeMVAlgebra.evalCube_mvOne, Set.range_subset_iff,
        MVAlgebra.FreeMVAlgebra.mem_oneset_iff]
      exact forall_congr' fun x ↦ by rw [hψ_eval]
    exact (closed_eq_of_polyFilter_eq hcl hret.isClosed hfilt) ▸ hret
  tfae_have 2 → 1 := by
    intro hret
    obtain ⟨η, -, rfl⟩ := (isZRetract_iff _).mp hret
    choose f hf using fun i : Fin k ↦
      MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_surjective k (η.coords i)
    refine ⟨k, f, ?_⟩
    have hrange : Set.range (tupleEvalCube f) = cubeToReal (Set.range η) := by
      ext y; constructor
      · rintro ⟨x, rfl⟩
        refine ⟨η x, ⟨x, rfl⟩, funext fun i ↦ ?_⟩
        change (((η x i : unitInterval) : ℝ)) =
          ((MVAlgebra.FreeMVAlgebra.evalCube (f i) x : unitInterval) : ℝ)
        rw [← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply, hf i]; rfl
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨x, funext fun i ↦ ?_⟩
        change ((MVAlgebra.FreeMVAlgebra.evalCube (f i) x : unitInterval) : ℝ) =
          (((η x i : unitInterval) : ℝ))
        rw [← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply, hf i]; rfl
    have hco : coherentSet f = cubeToReal (Set.range η) := by
      change convexHull ℝ (Set.range (tupleEvalCube f)) = _
      rw [hrange, hconv.convexHull_eq]
    ext y; rw [mem_coherentSetCube_iff, hco, mem_cubeToReal_iff]
  tfae_finish

/-- Equivalence between `IsCoherentSetCube C` and `IsZRetract C` for closed convex `C ⊆ [0, 1]^k`.
-/
theorem propZRet_coherent_iff_isZRetract {k : ℕ} {C : Set (Fin k → unitInterval)}
    (hcl : IsClosed C) (hconv : Convex ℝ (cubeToReal C)) :
    IsCoherentSetCube C ↔ IsZRetract C :=
  (propZRet_repaired hcl hconv).out 1 2

/-- Equivalence between `IsZRetract C` and `IsProjectiveMV (freeQuotient k C)` for closed convex
`C ⊆ [0, 1]^k`. -/
theorem propZRet_isZRetract_iff_isProjectiveMV {k : ℕ} {C : Set (Fin k → unitInterval)}
    (hcl : IsClosed C) (hconv : Convex ℝ (cubeToReal C)) :
    IsZRetract C ↔ MVAlgebra.IsProjectiveMV (freeQuotient k C) :=
  (propZRet_repaired hcl hconv).out 2 3

/-- Equivalence between `IsCoherentSetCube C` and `IsProjectiveMV (freeQuotient k C)` for closed
convex `C ⊆ [0, 1]^k`. -/
theorem propZRet_coherent_iff_isProjectiveMV {k : ℕ} {C : Set (Fin k → unitInterval)}
    (hcl : IsClosed C) (hconv : Convex ℝ (cubeToReal C)) :
    IsCoherentSetCube C ↔ MVAlgebra.IsProjectiveMV (freeQuotient k C) :=
  (propZRet_repaired hcl hconv).out 1 3

end Proposition51AndPropZRet

end Papers.arxiv_2303_06963
