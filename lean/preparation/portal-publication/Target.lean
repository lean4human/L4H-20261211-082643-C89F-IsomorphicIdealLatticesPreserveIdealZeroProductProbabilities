import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [Finite R] [Finite S],
    Nonempty (OrderIso (Ideal R) (Ideal S)) →
      ∀ (k : ℕ), 2 ≤ k →
        (Nat.card {I : Fin k → Ideal R // Finset.prod Finset.univ I = ⊥} : ℚ) /
            (Nat.card (Ideal R) : ℚ) ^ k =
          (Nat.card {J : Fin k → Ideal S // Finset.prod Finset.univ J = ⊥} : ℚ) /
            (Nat.card (Ideal S) : ℚ) ^ k
