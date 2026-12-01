import Schedule
namespace FM06.Dyadic
open LLS.Check
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
def rows700 : List Row := [(470843,19297), (472190,19301), (473538,19305), (474888,19309), (476240,19314), (477594,19318), (478950,19322), (480307,19326), (481667,19330), (483029,19334)]
theorem verify700 : walk 700 rows700 = true := by decide +kernel
theorem span700 : Span 700 710 := walk_sound _ _ verify700
def rows710 : List Row := [(484392,19339), (485758,19343), (487125,19347), (488494,19351), (489866,19355), (491239,19359), (492614,19363), (493991,19368), (495370,19372), (496750,19376)]
theorem verify710 : walk 710 rows710 = true := by decide +kernel
theorem span710 : Span 710 720 := walk_sound _ _ verify710
def rows720 : List Row := [(498133,19380), (499518,19384), (500904,19388), (502293,19392), (503683,19396), (505076,19400), (506470,19404), (507866,19408), (509264,19413), (510664,19417)]
theorem verify720 : walk 720 rows720 = true := by decide +kernel
theorem span720 : Span 720 730 := walk_sound _ _ verify720
def rows730 : List Row := [(512066,19421), (513470,19425), (514876,19429), (516284,19433), (517693,19437), (519105,19441), (520518,19445), (521934,19449), (523351,19453), (524770,19457)]
theorem verify730 : walk 730 rows730 = true := by decide +kernel
theorem span730 : Span 730 740 := walk_sound _ _ verify730
def rows740 : List Row := [(526192,19461), (527615,19465), (529040,19469), (530467,19473), (531896,19477), (533326,19481), (534759,19485), (536194,19489), (537630,19493), (539069,19497)]
theorem verify740 : walk 740 rows740 = true := by decide +kernel
theorem span740 : Span 740 750 := walk_sound _ _ verify740
def rows750 : List Row := [(540509,19501), (541951,19504), (543396,19508), (544842,19512), (546290,19516), (547740,19520), (549192,19524), (550646,19528), (552102,19532), (553559,19536)]
theorem verify750 : walk 750 rows750 = true := by decide +kernel
theorem span750 : Span 750 760 := walk_sound _ _ verify750
def rows760 : List Row := [(555019,19540), (556480,19544), (557944,19547), (559409,19551), (560877,19555), (562346,19559), (563817,19563), (565290,19567), (566765,19571), (568242,19574)]
theorem verify760 : walk 760 rows760 = true := by decide +kernel
theorem span760 : Span 760 770 := walk_sound _ _ verify760
def rows770 : List Row := [(569721,19578), (571201,19582), (572684,19586), (574169,19590), (575655,19594), (577144,19597), (578634,19601), (580126,19605), (581621,19609), (583117,19613)]
theorem verify770 : walk 770 rows770 = true := by decide +kernel
theorem span770 : Span 770 780 := walk_sound _ _ verify770
def rows780 : List Row := [(584615,19616), (586115,19620), (587617,19624), (589120,19628), (590626,19632), (592134,19635), (593643,19639), (595155,19643), (596668,19647), (598184,19650)]
theorem verify780 : walk 780 rows780 = true := by decide +kernel
theorem span780 : Span 780 790 := walk_sound _ _ verify780
def rows790 : List Row := [(599701,19654), (601220,19658), (602741,19662), (604264,19665), (605789,19669), (607316,19673), (608845,19676), (610376,19680), (611908,19684), (613443,19688)]
theorem verify790 : walk 790 rows790 = true := by decide +kernel
theorem span790 : Span 790 800 := walk_sound _ _ verify790
def rows800 : List Row := [(614979,19691), (616518,19695), (618058,19699), (619600,19702), (621145,19706), (622691,19710), (624239,19713), (625789,19717), (627340,19721), (628894,19724)]
theorem verify800 : walk 800 rows800 = true := by decide +kernel
theorem span800 : Span 800 810 := walk_sound _ _ verify800
def rows810 : List Row := [(630450,19728), (632008,19732), (633567,19735), (635129,19739), (636692,19742), (638257,19746), (639825,19750), (641394,19753), (642965,19757), (644538,19761)]
theorem verify810 : walk 810 rows810 = true := by decide +kernel
theorem span810 : Span 810 820 := walk_sound _ _ verify810
def rows820 : List Row := [(646113,19764), (647690,19768), (649268,19771), (650849,19775), (652432,19779), (654016,19782), (655603,19786), (657191,19789), (658781,19793), (660374,19796)]
theorem verify820 : walk 820 rows820 = true := by decide +kernel
theorem span820 : Span 820 830 := walk_sound _ _ verify820
def rows830 : List Row := [(661968,19800), (663564,19804), (665162,19807), (666762,19811), (668363,19814), (669967,19818), (671573,19821), (673180,19825), (674790,19828), (676401,19832)]
theorem verify830 : walk 830 rows830 = true := by decide +kernel
theorem span830 : Span 830 840 := walk_sound _ _ verify830
def rows840 : List Row := [(678015,19835), (679630,19839), (681247,19842), (682866,19846), (684487,19849), (686110,19853), (687735,19856), (689362,19860), (690991,19863), (692622,19867)]
theorem verify840 : walk 840 rows840 = true := by decide +kernel
theorem span840 : Span 840 850 := walk_sound _ _ verify840
def rows850 : List Row := [(694254,19870), (695889,19874), (697525,19877), (699163,19881), (700804,19884), (702446,19888), (704090,19891), (705736,19895), (707384,19898), (709034,19901)]
theorem verify850 : walk 850 rows850 = true := by decide +kernel
theorem span850 : Span 850 860 := walk_sound _ _ verify850
def rows860 : List Row := [(710686,19905), (712339,19908), (713995,19912), (715653,19915), (717312,19919), (718973,19922), (720637,19925), (722302,19929), (723969,19932), (725638,19936)]
theorem verify860 : walk 860 rows860 = true := by decide +kernel
theorem span860 : Span 860 870 := walk_sound _ _ verify860
def rows870 : List Row := [(727309,19939), (728982,19942), (730657,19946), (732334,19949), (734013,19953), (735693,19956), (737376,19959), (739060,19963), (740747,19966), (742435,19969)]
theorem verify870 : walk 870 rows870 = true := by decide +kernel
theorem span870 : Span 870 880 := walk_sound _ _ verify870
def rows880 : List Row := [(744125,19973), (745817,19976), (747511,19980), (749207,19983), (750905,19986), (752605,19990), (754307,19993), (756011,19996), (757716,20000), (759424,20003)]
theorem verify880 : walk 880 rows880 = true := by decide +kernel
theorem span880 : Span 880 890 := walk_sound _ _ verify880
def rows890 : List Row := [(761133,20006), (762845,20010), (764558,20013), (766273,20016), (767990,20019), (769709,20023), (771430,20026), (773153,20029), (774878,20033), (776605,20036)]
theorem verify890 : walk 890 rows890 = true := by decide +kernel
theorem span890 : Span 890 900 := walk_sound _ _ verify890
theorem batch600 : Span 700 900 := merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (span700) span710) span720) span730) span740) span750) span760) span770) span780) span790) span800) span810) span820) span830) span840) span850) span860) span870) span880) span890
end FM06.Dyadic
