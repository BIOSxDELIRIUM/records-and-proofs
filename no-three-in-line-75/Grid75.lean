import Geometry
/- Full upper and lower bound for the 75 by 75 square.
The Bielefeld configuration is given below in zero-based coordinates.
No external computation is assumed by the theorem. -/
namespace N75
open Grid
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option Elab.async false

def L150 : List P := []
theorem clean150 : Fits 75 L150 := by simp [Fits, Free, L150]

def L149 : List P := (74,64) :: L150
theorem clean149 : Fits 75 L149 := addpoint (p:=(74,64)) (L:=L150) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean150
def L148 : List P := (74,46) :: L149
theorem clean148 : Fits 75 L148 := addpoint (p:=(74,46)) (L:=L149) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean149
def L147 : List P := (73,34) :: L148
theorem clean147 : Fits 75 L147 := addpoint (p:=(73,34)) (L:=L148) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean148
def L146 : List P := (73,23) :: L147
theorem clean146 : Fits 75 L146 := addpoint (p:=(73,23)) (L:=L147) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean147
def L145 : List P := (72,46) :: L146
theorem clean145 : Fits 75 L145 := addpoint (p:=(72,46)) (L:=L146) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean146
def L144 : List P := (72,36) :: L145
theorem clean144 : Fits 75 L144 := addpoint (p:=(72,36)) (L:=L145) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean145
def L143 : List P := (71,40) :: L144
theorem clean143 : Fits 75 L143 := addpoint (p:=(71,40)) (L:=L144) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean144
def L142 : List P := (71,24) :: L143
theorem clean142 : Fits 75 L142 := addpoint (p:=(71,24)) (L:=L143) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean143
def L141 : List P := (70,54) :: L142
theorem clean141 : Fits 75 L141 := addpoint (p:=(70,54)) (L:=L142) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean142
def L140 : List P := (70,49) :: L141
theorem clean140 : Fits 75 L140 := addpoint (p:=(70,49)) (L:=L141) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean141
def L139 : List P := (69,69) :: L140
theorem clean139 : Fits 75 L139 := addpoint (p:=(69,69)) (L:=L140) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean140
def L138 : List P := (69,53) :: L139
theorem clean138 : Fits 75 L138 := addpoint (p:=(69,53)) (L:=L139) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean139
def L137 : List P := (68,29) :: L138
theorem clean137 : Fits 75 L137 := addpoint (p:=(68,29)) (L:=L138) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean138
def L136 : List P := (68,17) :: L137
theorem clean136 : Fits 75 L136 := addpoint (p:=(68,17)) (L:=L137) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean137
def L135 : List P := (67,59) :: L136
theorem clean135 : Fits 75 L135 := addpoint (p:=(67,59)) (L:=L136) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean136
def L134 : List P := (67,24) :: L135
theorem clean134 : Fits 75 L134 := addpoint (p:=(67,24)) (L:=L135) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean135
def L133 : List P := (66,25) :: L134
theorem clean133 : Fits 75 L133 := addpoint (p:=(66,25)) (L:=L134) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean134
def L132 : List P := (66,22) :: L133
theorem clean132 : Fits 75 L132 := addpoint (p:=(66,22)) (L:=L133) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean133
def L131 : List P := (65,61) :: L132
theorem clean131 : Fits 75 L131 := addpoint (p:=(65,61)) (L:=L132) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean132
def L130 : List P := (65,12) :: L131
theorem clean130 : Fits 75 L130 := addpoint (p:=(65,12)) (L:=L131) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean131
def L129 : List P := (64,17) :: L130
theorem clean129 : Fits 75 L129 := addpoint (p:=(64,17)) (L:=L130) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean130
def L128 : List P := (64,0) :: L129
theorem clean128 : Fits 75 L128 := addpoint (p:=(64,0)) (L:=L129) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean129
def L127 : List P := (63,53) :: L128
theorem clean127 : Fits 75 L127 := addpoint (p:=(63,53)) (L:=L128) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean128
def L126 : List P := (63,48) :: L127
theorem clean126 : Fits 75 L126 := addpoint (p:=(63,48)) (L:=L127) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean127
def L125 : List P := (62,65) :: L126
theorem clean125 : Fits 75 L125 := addpoint (p:=(62,65)) (L:=L126) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean126
def L124 : List P := (62,37) :: L125
theorem clean124 : Fits 75 L124 := addpoint (p:=(62,37)) (L:=L125) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean125
def L123 : List P := (61,42) :: L124
theorem clean123 : Fits 75 L123 := addpoint (p:=(61,42)) (L:=L124) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean124
def L122 : List P := (61,9) :: L123
theorem clean122 : Fits 75 L122 := addpoint (p:=(61,9)) (L:=L123) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean123
def L121 : List P := (60,59) :: L122
theorem clean121 : Fits 75 L121 := addpoint (p:=(60,59)) (L:=L122) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean122
def L120 : List P := (60,55) :: L121
theorem clean120 : Fits 75 L120 := addpoint (p:=(60,55)) (L:=L121) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean121
def L119 : List P := (59,14) :: L120
theorem clean119 : Fits 75 L119 := addpoint (p:=(59,14)) (L:=L120) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean120
def L118 : List P := (59,7) :: L119
theorem clean118 : Fits 75 L118 := addpoint (p:=(59,7)) (L:=L119) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean119
def L117 : List P := (58,43) :: L118
theorem clean117 : Fits 75 L117 := addpoint (p:=(58,43)) (L:=L118) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean118
def L116 : List P := (58,35) :: L117
theorem clean116 : Fits 75 L116 := addpoint (p:=(58,35)) (L:=L117) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean117
def L115 : List P := (57,68) :: L116
theorem clean115 : Fits 75 L115 := addpoint (p:=(57,68)) (L:=L116) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean116
def L114 : List P := (57,64) :: L115
theorem clean114 : Fits 75 L114 := addpoint (p:=(57,64)) (L:=L115) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean115
def L113 : List P := (56,48) :: L114
theorem clean113 : Fits 75 L113 := addpoint (p:=(56,48)) (L:=L114) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean114
def L112 : List P := (56,36) :: L113
theorem clean112 : Fits 75 L112 := addpoint (p:=(56,36)) (L:=L113) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean113
def L111 : List P := (55,31) :: L112
theorem clean111 : Fits 75 L111 := addpoint (p:=(55,31)) (L:=L112) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean112
def L110 : List P := (55,14) :: L111
theorem clean110 : Fits 75 L110 := addpoint (p:=(55,14)) (L:=L111) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean111
def L109 : List P := (54,42) :: L110
theorem clean109 : Fits 75 L109 := addpoint (p:=(54,42)) (L:=L110) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean110
def L108 : List P := (54,4) :: L109
theorem clean108 : Fits 75 L108 := addpoint (p:=(54,4)) (L:=L109) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean109
def L107 : List P := (53,11) :: L108
theorem clean107 : Fits 75 L107 := addpoint (p:=(53,11)) (L:=L108) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean108
def L106 : List P := (53,5) :: L107
theorem clean106 : Fits 75 L106 := addpoint (p:=(53,5)) (L:=L107) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean107
def L105 : List P := (52,66) :: L106
theorem clean105 : Fits 75 L105 := addpoint (p:=(52,66)) (L:=L106) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean106
def L104 : List P := (52,23) :: L105
theorem clean104 : Fits 75 L104 := addpoint (p:=(52,23)) (L:=L105) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean105
def L103 : List P := (51,73) :: L104
theorem clean103 : Fits 75 L103 := addpoint (p:=(51,73)) (L:=L104) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean104
def L102 : List P := (51,52) :: L103
theorem clean102 : Fits 75 L102 := addpoint (p:=(51,52)) (L:=L103) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean103
def L101 : List P := (50,71) :: L102
theorem clean101 : Fits 75 L101 := addpoint (p:=(50,71)) (L:=L102) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean102
def L100 : List P := (50,67) :: L101
theorem clean100 : Fits 75 L100 := addpoint (p:=(50,67)) (L:=L101) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean101
def L99 : List P := (49,66) :: L100
theorem clean99 : Fits 75 L99 := addpoint (p:=(49,66)) (L:=L100) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean100
def L98 : List P := (49,4) :: L99
theorem clean98 : Fits 75 L98 := addpoint (p:=(49,4)) (L:=L99) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean99
def L97 : List P := (48,18) :: L98
theorem clean97 : Fits 75 L97 := addpoint (p:=(48,18)) (L:=L98) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean98
def L96 : List P := (48,11) :: L97
theorem clean96 : Fits 75 L96 := addpoint (p:=(48,11)) (L:=L97) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean97
def L95 : List P := (47,45) :: L96
theorem clean95 : Fits 75 L95 := addpoint (p:=(47,45)) (L:=L96) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean96
def L94 : List P := (47,41) :: L95
theorem clean94 : Fits 75 L94 := addpoint (p:=(47,41)) (L:=L95) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean95
def L93 : List P := (46,2) :: L94
theorem clean93 : Fits 75 L93 := addpoint (p:=(46,2)) (L:=L94) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean94
def L92 : List P := (46,0) :: L93
theorem clean92 : Fits 75 L92 := addpoint (p:=(46,0)) (L:=L93) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean93
def L91 : List P := (45,68) :: L92
theorem clean91 : Fits 75 L91 := addpoint (p:=(45,68)) (L:=L92) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean92
def L90 : List P := (45,27) :: L91
theorem clean90 : Fits 75 L90 := addpoint (p:=(45,27)) (L:=L91) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean91
def L89 : List P := (44,35) :: L90
theorem clean89 : Fits 75 L89 := addpoint (p:=(44,35)) (L:=L90) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean90
def L88 : List P := (44,33) :: L89
theorem clean88 : Fits 75 L88 := addpoint (p:=(44,33)) (L:=L89) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean89
def L87 : List P := (43,55) :: L88
theorem clean87 : Fits 75 L87 := addpoint (p:=(43,55)) (L:=L88) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean88
def L86 : List P := (43,16) :: L87
theorem clean86 : Fits 75 L86 := addpoint (p:=(43,16)) (L:=L87) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean87
def L85 : List P := (42,20) :: L86
theorem clean85 : Fits 75 L85 := addpoint (p:=(42,20)) (L:=L86) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean86
def L84 : List P := (42,13) :: L85
theorem clean84 : Fits 75 L84 := addpoint (p:=(42,13)) (L:=L85) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean85
def L83 : List P := (41,44) :: L84
theorem clean83 : Fits 75 L83 := addpoint (p:=(41,44)) (L:=L84) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean84
def L82 : List P := (41,27) :: L83
theorem clean82 : Fits 75 L82 := addpoint (p:=(41,27)) (L:=L83) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean83
def L81 : List P := (40,73) :: L82
theorem clean81 : Fits 75 L81 := addpoint (p:=(40,73)) (L:=L82) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean82
def L80 : List P := (40,3) :: L81
theorem clean80 : Fits 75 L80 := addpoint (p:=(40,3)) (L:=L81) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean81
def L79 : List P := (39,58) :: L80
theorem clean79 : Fits 75 L79 := addpoint (p:=(39,58)) (L:=L80) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean80
def L78 : List P := (39,44) :: L79
theorem clean78 : Fits 75 L78 := addpoint (p:=(39,44)) (L:=L79) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean79
def L77 : List P := (38,72) :: L78
theorem clean77 : Fits 75 L77 := addpoint (p:=(38,72)) (L:=L78) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean78
def L76 : List P := (38,56) :: L77
theorem clean76 : Fits 75 L76 := addpoint (p:=(38,56)) (L:=L77) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean77
def L75 : List P := (37,62) :: L76
theorem clean75 : Fits 75 L75 := addpoint (p:=(37,62)) (L:=L76) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean76
def L74 : List P := (37,12) :: L75
theorem clean74 : Fits 75 L74 := addpoint (p:=(37,12)) (L:=L75) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean75
def L73 : List P := (36,18) :: L74
theorem clean73 : Fits 75 L73 := addpoint (p:=(36,18)) (L:=L74) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean74
def L72 : List P := (36,2) :: L73
theorem clean72 : Fits 75 L72 := addpoint (p:=(36,2)) (L:=L73) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean73
def L71 : List P := (35,30) :: L72
theorem clean71 : Fits 75 L71 := addpoint (p:=(35,30)) (L:=L72) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean72
def L70 : List P := (35,16) :: L71
theorem clean70 : Fits 75 L70 := addpoint (p:=(35,16)) (L:=L71) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean71
def L69 : List P := (34,71) :: L70
theorem clean69 : Fits 75 L69 := addpoint (p:=(34,71)) (L:=L70) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean70
def L68 : List P := (34,1) :: L69
theorem clean68 : Fits 75 L68 := addpoint (p:=(34,1)) (L:=L69) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean69
def L67 : List P := (33,47) :: L68
theorem clean67 : Fits 75 L67 := addpoint (p:=(33,47)) (L:=L68) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean68
def L66 : List P := (33,30) :: L67
theorem clean66 : Fits 75 L66 := addpoint (p:=(33,30)) (L:=L67) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean67
def L65 : List P := (32,61) :: L66
theorem clean65 : Fits 75 L65 := addpoint (p:=(32,61)) (L:=L66) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean66
def L64 : List P := (32,54) :: L65
theorem clean64 : Fits 75 L64 := addpoint (p:=(32,54)) (L:=L65) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean65
def L63 : List P := (31,58) :: L64
theorem clean63 : Fits 75 L63 := addpoint (p:=(31,58)) (L:=L64) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean64
def L62 : List P := (31,19) :: L63
theorem clean62 : Fits 75 L62 := addpoint (p:=(31,19)) (L:=L63) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean63
def L61 : List P := (30,41) :: L62
theorem clean61 : Fits 75 L61 := addpoint (p:=(30,41)) (L:=L62) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean62
def L60 : List P := (30,39) :: L61
theorem clean60 : Fits 75 L60 := addpoint (p:=(30,39)) (L:=L61) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean61
def L59 : List P := (29,47) :: L60
theorem clean59 : Fits 75 L59 := addpoint (p:=(29,47)) (L:=L60) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean60
def L58 : List P := (29,6) :: L59
theorem clean58 : Fits 75 L58 := addpoint (p:=(29,6)) (L:=L59) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean59
def L57 : List P := (28,74) :: L58
theorem clean57 : Fits 75 L57 := addpoint (p:=(28,74)) (L:=L58) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean58
def L56 : List P := (28,72) :: L57
theorem clean56 : Fits 75 L56 := addpoint (p:=(28,72)) (L:=L57) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean57
def L55 : List P := (27,33) :: L56
theorem clean55 : Fits 75 L55 := addpoint (p:=(27,33)) (L:=L56) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean56
def L54 : List P := (27,29) :: L55
theorem clean54 : Fits 75 L54 := addpoint (p:=(27,29)) (L:=L55) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean55
def L53 : List P := (26,63) :: L54
theorem clean53 : Fits 75 L53 := addpoint (p:=(26,63)) (L:=L54) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean54
def L52 : List P := (26,56) :: L53
theorem clean52 : Fits 75 L52 := addpoint (p:=(26,56)) (L:=L53) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean53
def L51 : List P := (25,70) :: L52
theorem clean51 : Fits 75 L51 := addpoint (p:=(25,70)) (L:=L52) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean52
def L50 : List P := (25,8) :: L51
theorem clean50 : Fits 75 L50 := addpoint (p:=(25,8)) (L:=L51) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean51
def L49 : List P := (24,7) :: L50
theorem clean49 : Fits 75 L49 := addpoint (p:=(24,7)) (L:=L50) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean50
def L48 : List P := (24,3) :: L49
theorem clean48 : Fits 75 L48 := addpoint (p:=(24,3)) (L:=L49) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean49
def L47 : List P := (23,22) :: L48
theorem clean47 : Fits 75 L47 := addpoint (p:=(23,22)) (L:=L48) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean48
def L46 : List P := (23,1) :: L47
theorem clean46 : Fits 75 L46 := addpoint (p:=(23,1)) (L:=L47) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean47
def L45 : List P := (22,51) :: L46
theorem clean45 : Fits 75 L45 := addpoint (p:=(22,51)) (L:=L46) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean46
def L44 : List P := (22,8) :: L45
theorem clean44 : Fits 75 L44 := addpoint (p:=(22,8)) (L:=L45) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean45
def L43 : List P := (21,69) :: L44
theorem clean43 : Fits 75 L43 := addpoint (p:=(21,69)) (L:=L44) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean44
def L42 : List P := (21,63) :: L43
theorem clean42 : Fits 75 L42 := addpoint (p:=(21,63)) (L:=L43) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean43
def L41 : List P := (20,70) :: L42
theorem clean41 : Fits 75 L41 := addpoint (p:=(20,70)) (L:=L42) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean42
def L40 : List P := (20,32) :: L41
theorem clean40 : Fits 75 L40 := addpoint (p:=(20,32)) (L:=L41) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean41
def L39 : List P := (19,60) :: L40
theorem clean39 : Fits 75 L39 := addpoint (p:=(19,60)) (L:=L40) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean40
def L38 : List P := (19,43) :: L39
theorem clean38 : Fits 75 L38 := addpoint (p:=(19,43)) (L:=L39) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean39
def L37 : List P := (18,38) :: L38
theorem clean37 : Fits 75 L37 := addpoint (p:=(18,38)) (L:=L38) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean38
def L36 : List P := (18,26) :: L37
theorem clean36 : Fits 75 L36 := addpoint (p:=(18,26)) (L:=L37) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean37
def L35 : List P := (17,10) :: L36
theorem clean35 : Fits 75 L35 := addpoint (p:=(17,10)) (L:=L36) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean36
def L34 : List P := (17,6) :: L35
theorem clean34 : Fits 75 L34 := addpoint (p:=(17,6)) (L:=L35) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean35
def L33 : List P := (16,39) :: L34
theorem clean33 : Fits 75 L33 := addpoint (p:=(16,39)) (L:=L34) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean34
def L32 : List P := (16,31) :: L33
theorem clean32 : Fits 75 L32 := addpoint (p:=(16,31)) (L:=L33) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean33
def L31 : List P := (15,67) :: L32
theorem clean31 : Fits 75 L31 := addpoint (p:=(15,67)) (L:=L32) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean32
def L30 : List P := (15,60) :: L31
theorem clean30 : Fits 75 L30 := addpoint (p:=(15,60)) (L:=L31) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean31
def L29 : List P := (14,19) :: L30
theorem clean29 : Fits 75 L29 := addpoint (p:=(14,19)) (L:=L30) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean30
def L28 : List P := (14,15) :: L29
theorem clean28 : Fits 75 L28 := addpoint (p:=(14,15)) (L:=L29) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean29
def L27 : List P := (13,65) :: L28
theorem clean27 : Fits 75 L27 := addpoint (p:=(13,65)) (L:=L28) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean28
def L26 : List P := (13,32) :: L27
theorem clean26 : Fits 75 L26 := addpoint (p:=(13,32)) (L:=L27) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean27
def L25 : List P := (12,37) :: L26
theorem clean25 : Fits 75 L25 := addpoint (p:=(12,37)) (L:=L26) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean26
def L24 : List P := (12,9) :: L25
theorem clean24 : Fits 75 L24 := addpoint (p:=(12,9)) (L:=L25) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean25
def L23 : List P := (11,26) :: L24
theorem clean23 : Fits 75 L23 := addpoint (p:=(11,26)) (L:=L24) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean24
def L22 : List P := (11,21) :: L23
theorem clean22 : Fits 75 L22 := addpoint (p:=(11,21)) (L:=L23) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean23
def L21 : List P := (10,74) :: L22
theorem clean21 : Fits 75 L21 := addpoint (p:=(10,74)) (L:=L22) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean22
def L20 : List P := (10,57) :: L21
theorem clean20 : Fits 75 L20 := addpoint (p:=(10,57)) (L:=L21) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean21
def L19 : List P := (9,62) :: L20
theorem clean19 : Fits 75 L19 := addpoint (p:=(9,62)) (L:=L20) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean20
def L18 : List P := (9,13) :: L19
theorem clean18 : Fits 75 L18 := addpoint (p:=(9,13)) (L:=L19) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean19
def L17 : List P := (8,52) :: L18
theorem clean17 : Fits 75 L17 := addpoint (p:=(8,52)) (L:=L18) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean18
def L16 : List P := (8,49) :: L17
theorem clean16 : Fits 75 L16 := addpoint (p:=(8,49)) (L:=L17) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean17
def L15 : List P := (7,50) :: L16
theorem clean15 : Fits 75 L15 := addpoint (p:=(7,50)) (L:=L16) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean16
def L14 : List P := (7,15) :: L15
theorem clean14 : Fits 75 L14 := addpoint (p:=(7,15)) (L:=L15) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean15
def L13 : List P := (6,57) :: L14
theorem clean13 : Fits 75 L13 := addpoint (p:=(6,57)) (L:=L14) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean14
def L12 : List P := (6,45) :: L13
theorem clean12 : Fits 75 L12 := addpoint (p:=(6,45)) (L:=L13) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean13
def L11 : List P := (5,21) :: L12
theorem clean11 : Fits 75 L11 := addpoint (p:=(5,21)) (L:=L12) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean12
def L10 : List P := (5,5) :: L11
theorem clean10 : Fits 75 L10 := addpoint (p:=(5,5)) (L:=L11) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean11
def L9 : List P := (4,25) :: L10
theorem clean9 : Fits 75 L9 := addpoint (p:=(4,25)) (L:=L10) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean10
def L8 : List P := (4,20) :: L9
theorem clean8 : Fits 75 L8 := addpoint (p:=(4,20)) (L:=L9) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean9
def L7 : List P := (3,50) :: L8
theorem clean7 : Fits 75 L7 := addpoint (p:=(3,50)) (L:=L8) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean8
def L6 : List P := (3,34) :: L7
theorem clean6 : Fits 75 L6 := addpoint (p:=(3,34)) (L:=L7) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean7
def L5 : List P := (2,38) :: L6
theorem clean5 : Fits 75 L5 := addpoint (p:=(2,38)) (L:=L6) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean6
def L4 : List P := (2,28) :: L5
theorem clean4 : Fits 75 L4 := addpoint (p:=(2,28)) (L:=L5) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean5
def L3 : List P := (1,51) :: L4
theorem clean3 : Fits 75 L3 := addpoint (p:=(1,51)) (L:=L4) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean4
def L2 : List P := (1,40) :: L3
theorem clean2 : Fits 75 L2 := addpoint (p:=(1,40)) (L:=L3) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean3
def L1 : List P := (0,28) :: L2
theorem clean1 : Fits 75 L1 := addpoint (p:=(0,28)) (L:=L2) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean2
def L0 : List P := (0,10) :: L1
theorem clean0 : Fits 75 L0 := addpoint (p:=(0,10)) (L:=L1) (by decide +kernel) (by decide +kernel) (by decide +kernel) clean1

theorem fits : Fits 75 L0 := clean0

theorem exact_value :
    (∃ L : List P, Fits 75 L ∧ L.length = 150) ∧
    (∀ L : List P, Fits 75 L → L.length ≤ 150) :=
  ⟨⟨L0, fits, by decide +kernel⟩, fun L h => upper 75 L h⟩
#print axioms exact_value
end N75

