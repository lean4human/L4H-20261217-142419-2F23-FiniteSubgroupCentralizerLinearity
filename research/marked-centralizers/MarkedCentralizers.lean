import Target
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Tactic

open Subgroup

namespace MarkedCentralizers

private theorem locallyFinite_pi {ι A : Type*} [Group A] [Finite A]
    (S : Set (ι → A)) (hs : S.Finite) : Finite (closure S) := by
  let : Finite S := hs.to_subtype
  let profile (i : ι) (a : S) := a.val i
  let reconstruct : ((S → A) → A) →* (ι → A) :=
    { toFun := fun f i => f (profile i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let : Finite reconstruct.range := Finite.of_surjective _ reconstruct.rangeRestrict_surjective
  have incl : closure S ≤ reconstruct.range := by
    apply (closure_le _).mpr
    intro a ha
    exact ⟨fun f => f ⟨a, ha⟩, rfl⟩
  exact Finite.of_injective (Subgroup.inclusion incl) (Subgroup.inclusion_injective incl)

private theorem locallyFinite_injective {A B : Type*} [Group A] [Group B]
    (φ : A →* B) (inj : Function.Injective φ)
    (locallyFinite : ∀ S : Set B, S.Finite → Finite (closure S))
    (S : Set A) (hs : S.Finite) : Finite (closure S) := by
  have eq : (closure S).map φ = closure (φ '' S) := MonoidHom.map_closure φ S
  let : Finite ((closure S).map φ) := eq ▸ locallyFinite _ (hs.image φ)
  let e := (closure S).equivMapOfInjective φ inj
  exact Finite.of_injective e e.injective

private abbrev S3 := Equiv.Perm (Fin 3)

private def transposition : S3 := Equiv.swap 0 1

private def threeCycle : S3 := Equiv.swap 0 1 * Equiv.swap 1 2

private theorem commuting_transposition :
    ∀ g : S3, g * transposition = transposition * g → g = 1 ∨ g = transposition := by
  decide

private theorem cycle_ne_one : threeCycle ≠ 1 := by decide

private theorem sign_cycle : threeCycle.sign = 1 := by
  simp [threeCycle]

private theorem sign_transposition : transposition.sign ≠ 1 := by
  simp [transposition]

private def compatibleSigns : Subgroup (ℕ → S3) where
  carrier := {f | ∀ n, (f n).sign = (f 0).sign}
  one_mem' := by intro n; rfl
  mul_mem' {f g} hf hg := by
    intro n
    change (f n * g n).sign = (f 0 * g 0).sign
    change ∀ n, (f n).sign = (f 0).sign at hf
    change ∀ n, (g n).sign = (g 0).sign at hg
    simp [hf n, hg n]
  inv_mem' {f} hf := by
    intro n
    change (f n)⁻¹.sign = (f 0)⁻¹.sign
    change ∀ n, (f n).sign = (f 0).sign at hf
    simp [hf n]

private abbrev D := ↥compatibleSigns

private def t : D := ⟨fun _ => transposition, fun _ => rfl⟩

private theorem t_sq : t * t = 1 := by
  apply Subtype.ext
  funext n
  exact Equiv.swap_mul_self 0 1

private theorem t_inv : t⁻¹ = t :=
  inv_eq_of_mul_eq_one_right t_sq

private theorem D_infinite : Infinite D := by
  let atIndex (n : ℕ) : D := ⟨fun i => if i = n then threeCycle else 1, by
    intro i
    change (if i = n then threeCycle else 1).sign = (if 0 = n then threeCycle else 1).sign
    split <;> split <;> simp [sign_cycle]⟩
  refine Infinite.of_injective atIndex ?_
  intro i j h
  by_contra different
  have at_i := congrArg (fun f : D => f.val i) h
  exact cycle_ne_one (by simpa [atIndex, different] using at_i)

private theorem centralizes_t {g : D} (h : g * t = t * g) : g = 1 ∨ g = t := by
  have coord n := commuting_transposition (g.val n) (congrArg (fun f : D => f.val n) h)
  rcases coord 0 with first | first
  · left
    apply Subtype.ext
    funext n
    rcases coord n with equal | equal
    · exact equal
    · have signs := g.property n
      rw [equal, first, map_one] at signs
      exact (sign_transposition signs).elim
  · right
    apply Subtype.ext
    funext n
    rcases coord n with equal | equal
    · have signs := g.property n
      rw [equal, first, map_one] at signs
      exact (sign_transposition signs.symm).elim
    · exact equal

private abbrev G := D × D × D

private def r : G := (t, 1, t)
private def s : G := (1, t, t)
private def u : G := (t, t, 1)

private def marked : Subgroup G where
  carrier := {g | g = 1 ∨ g = r ∨ g = s ∨ g = u}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    change a = 1 ∨ a = r ∨ a = s ∨ a = u at ha
    change b = 1 ∨ b = r ∨ b = s ∨ b = u at hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      simp [r, s, u, Prod.mul_def, t_sq]
  inv_mem' {a} ha := by
    change a = 1 ∨ a = r ∨ a = s ∨ a = u at ha
    rcases ha with rfl | rfl | rfl | rfl <;>
      simp [r, s, u, t_inv]

private theorem marked_finite : Finite marked := by
  apply Set.Finite.to_subtype (s := (marked : Set G))
  exact (show ({1, r, s, u} : Set G).Finite from by simp)

private theorem common_finite : Finite (Subgroup.centralizer (marked : Set G)) := by
  have rmem : r ∈ marked := Or.inr (Or.inl rfl)
  have smem : s ∈ marked := Or.inr (Or.inr (Or.inl rfl))
  have finiteT : ({1, t} : Set D).Finite := by simp
  let f (g : Subgroup.centralizer (marked : Set G)) :
      ({1, t} : Set D) × ({1, t} : Set D) × ({1, t} : Set D) := by
    have hr := Subgroup.mem_centralizer_iff.mp g.property r rmem
    have hs := Subgroup.mem_centralizer_iff.mp g.property s smem
    exact (⟨g.val.1, centralizes_t (congrArg Prod.fst hr.symm)⟩,
      ⟨g.val.2.1, centralizes_t (congrArg (fun x : G => x.2.1) hs.symm)⟩,
      ⟨g.val.2.2, centralizes_t (congrArg (fun x : G => x.2.2) hs.symm)⟩)
  let : Finite ({1, t} : Set D) := finiteT.to_subtype
  apply Finite.of_injective f
  intro a b eq
  apply Subtype.ext
  exact Prod.ext (congrArg (fun w => w.1.val) eq)
    (Prod.ext (congrArg (fun w => w.2.1.val) eq) (congrArg (fun w => w.2.2.val) eq))

private theorem individual_infinite (h : marked) :
    Infinite (Subgroup.centralizer ({h.val} : Set G)) := by
  let : Infinite D := D_infinite
  have first (same : h.val.1 = 1) : Infinite (Subgroup.centralizer ({h.val} : Set G)) := by
    let f (a : D) : Subgroup.centralizer ({h.val} : Set G) :=
      ⟨(a, 1, 1), mem_centralizer_singleton_iff.mpr (by simp [Prod.mul_def, same])⟩
    exact Infinite.of_injective f fun _ _ eq => congrArg (fun z => z.val.1) eq
  have second (same : h.val.2.1 = 1) : Infinite (Subgroup.centralizer ({h.val} : Set G)) := by
    let f (a : D) : Subgroup.centralizer ({h.val} : Set G) :=
      ⟨(1, a, 1), mem_centralizer_singleton_iff.mpr (by simp [Prod.mul_def, same])⟩
    exact Infinite.of_injective f fun _ _ eq => congrArg (fun z => z.val.2.1) eq
  have third (same : h.val.2.2 = 1) : Infinite (Subgroup.centralizer ({h.val} : Set G)) := by
    let f (a : D) : Subgroup.centralizer ({h.val} : Set G) :=
      ⟨(1, 1, a), mem_centralizer_singleton_iff.mpr (by simp [Prod.mul_def, same])⟩
    exact Infinite.of_injective f fun _ _ eq => congrArg (fun z => z.val.2.2) eq
  rcases h.property with h1 | hr | hs | hu
  · exact first (by rw [h1]; rfl)
  · exact second (by rw [hr]; rfl)
  · exact first (by rw [hs]; rfl)
  · exact third (by rw [hu]; rfl)

private def embedding : G →* (ℕ × Fin 3 → S3) where
  toFun g i := if i.2 = 0 then g.1.val i.1 else if i.2 = 1 then g.2.1.val i.1 else g.2.2.val i.1
  map_one' := by funext i; split <;> first | rfl | split <;> rfl
  map_mul' a b := by
    funext i
    by_cases first : i.2 = 0
    · simp [first]
    · by_cases second : i.2 = 1 <;> simp [first, second]

private theorem embedding_injective : Function.Injective embedding := by
  intro a b eq
  apply Prod.ext
  · apply Subtype.ext
    funext n
    have h := congrFun eq (n, 0)
    simpa [embedding] using h
  · apply Prod.ext
    · apply Subtype.ext
      funext n
      have h := congrFun eq (n, 1)
      simpa [embedding] using h
    · apply Subtype.ext
      funext n
      have h := congrFun eq (n, 2)
      simpa [embedding] using h

/-- In a locally finite group a finite common centralizer need not give a
finite centralizer of any element of the marked subgroup. -/
theorem finite_common_centralizer_infinite_individual :
    ∃ (G : Type) (_ : Group G),
      (∀ S : Set G, S.Finite → Finite (Subgroup.closure S)) ∧
      ∃ H : Subgroup G, Finite H ∧ Finite (Subgroup.centralizer (H : Set G)) ∧
        ∀ h : H, Infinite (Subgroup.centralizer ({h.val} : Set G)) :=
  ⟨G, inferInstance, locallyFinite_injective embedding embedding_injective locallyFinite_pi,
    marked, marked_finite, common_finite, individual_infinite⟩

end MarkedCentralizers

#print axioms MarkedCentralizers.finite_common_centralizer_infinite_individual
