import EntropiePerm.Satz3Abschluss

/-! # Axiomprüfung für den geometrischen Anschluss von Satz 3 -/

namespace EntropiePerm.Satz3Beweis

theorem satz3_aus_differenzdaten (h : Differenzdaten) : Satz3 :=
  satz3_aus_geometrie musterKopplung h

#print axioms abstandsklassen
#print axioms rangabstand_aus_geometrie
#print axioms satz3_aus_geometrie
#print axioms differenzniveau_null
#print axioms ordnungspolytop_volumen
#print axioms musterKopplung
#print axioms differenzniveau_fast_nie
#print axioms differenz_momente
#print axioms kleineKugeln_sekante
#print axioms satz3_aus_differenzdaten
#print axioms differenz_ableitung_aus_schnittlogform
#print axioms satz3_aus_schnittlogform
#print axioms schnittlogform_aus_brunn_minkowski
#print axioms satz3_aus_brunn_minkowski

#print axioms EntropiePerm.Ho.prekopa_leindler
#print axioms EntropiePerm.Ho.prekopa_leindler_indicator
#print axioms brunnMinkowskiKompakt
#print axioms EntropiePerm.satz3

example : EntropiePerm.Satz3 := EntropiePerm.satz3

end EntropiePerm.Satz3Beweis
