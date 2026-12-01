import Schedule
namespace FM06.Dyadic
open LLS.Check
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000
def rows500 : List Row := [(240226,18303), (241188,18308), (242152,18314), (243117,18320), (244085,18326), (245055,18332), (246026,18338), (246999,18344), (247975,18349), (248952,18355)]
theorem verify500 : walk 500 rows500 = true := by decide +kernel
theorem span500 : Span 500 510 := walk_sound _ _ verify500
def rows510 : List Row := [(249931,18361), (250912,18367), (251895,18373), (252880,18378), (253867,18384), (254856,18390), (255846,18396), (256839,18401), (257834,18407), (258830,18413)]
theorem verify510 : walk 510 rows510 = true := by decide +kernel
theorem span510 : Span 510 520 := walk_sound _ _ verify510
def rows520 : List Row := [(259828,18418), (260829,18424), (261831,18430), (262835,18435), (263841,18441), (264849,18447), (265859,18452), (266871,18458), (267885,18464), (268900,18469)]
theorem verify520 : walk 520 rows520 = true := by decide +kernel
theorem span520 : Span 520 530 := walk_sound _ _ verify520
def rows530 : List Row := [(269918,18475), (270938,18480), (271959,18486), (272982,18491), (274008,18497), (275035,18502), (276064,18508), (277095,18513), (278128,18519), (279163,18524)]
theorem verify530 : walk 530 rows530 = true := by decide +kernel
theorem span530 : Span 530 540 := walk_sound _ _ verify530
def rows540 : List Row := [(280200,18530), (281238,18535), (282279,18541), (283322,18546), (284366,18552), (285413,18557), (286461,18563), (287511,18568), (288563,18573), (289618,18579)]
theorem verify540 : walk 540 rows540 = true := by decide +kernel
theorem span540 : Span 540 550 := walk_sound _ _ verify540
def rows550 : List Row := [(290674,18584), (291732,18589), (292791,18595), (293853,18600), (294917,18606), (295983,18611), (297050,18616), (298120,18621), (299191,18627), (300264,18632)]
theorem verify550 : walk 550 rows550 = true := by decide +kernel
theorem span550 : Span 550 560 := walk_sound _ _ verify550
def rows560 : List Row := [(301340,18637), (302417,18643), (303496,18648), (304577,18653), (305660,18658), (306745,18664), (307832,18669), (308920,18674), (310011,18679), (311103,18684)]
theorem verify560 : walk 560 rows560 = true := by decide +kernel
theorem span560 : Span 560 570 := walk_sound _ _ verify560
def rows570 : List Row := [(312198,18690), (313294,18695), (314393,18700), (315493,18705), (316595,18710), (317699,18715), (318805,18721), (319913,18726), (321023,18731), (322135,18736)]
theorem verify570 : walk 570 rows570 = true := by decide +kernel
theorem span570 : Span 570 580 := walk_sound _ _ verify570
def rows580 : List Row := [(323248,18741), (324364,18746), (325481,18751), (326601,18756), (327722,18761), (328846,18766), (329971,18771), (331098,18776), (332227,18782), (333358,18787)]
theorem verify580 : walk 580 rows580 = true := by decide +kernel
theorem span580 : Span 580 590 := walk_sound _ _ verify580
def rows590 : List Row := [(334491,18792), (335626,18797), (336762,18802), (337901,18807), (339042,18812), (340184,18816), (341329,18821), (342475,18826), (343623,18831), (344774,18836)]
theorem verify590 : walk 590 rows590 = true := by decide +kernel
theorem span590 : Span 590 600 := walk_sound _ _ verify590
def rows600 : List Row := [(345926,18841), (347080,18846), (348236,18851), (349394,18856), (350553,18861), (351715,18866), (352879,18871), (354044,18875), (355212,18880), (356381,18885)]
theorem verify600 : walk 600 rows600 = true := by decide +kernel
theorem span600 : Span 600 610 := walk_sound _ _ verify600
def rows610 : List Row := [(357553,18890), (358726,18895), (359901,18900), (361078,18905), (362257,18909), (363438,18914), (364621,18919), (365806,18924), (366993,18929), (368181,18933)]
theorem verify610 : walk 610 rows610 = true := by decide +kernel
theorem span610 : Span 610 620 := walk_sound _ _ verify610
def rows620 : List Row := [(369372,18938), (370564,18943), (371759,18948), (372955,18952), (374153,18957), (375353,18962), (376556,18967), (377760,18971), (378965,18976), (380173,18981)]
theorem verify620 : walk 620 rows620 = true := by decide +kernel
theorem span620 : Span 620 630 := walk_sound _ _ verify620
def rows630 : List Row := [(381383,18985), (382595,18990), (383808,18995), (385024,18999), (386241,19004), (387461,19009), (388682,19013), (389905,19018), (391131,19023), (392358,19027)]
theorem verify630 : walk 630 rows630 = true := by decide +kernel
theorem span630 : Span 630 640 := walk_sound _ _ verify630
def rows640 : List Row := [(393587,19032), (394818,19037), (396050,19041), (397285,19046), (398522,19050), (399760,19055), (401001,19059), (402243,19064), (403488,19069), (404734,19073)]
theorem verify640 : walk 640 rows640 = true := by decide +kernel
theorem span640 : Span 640 650 := walk_sound _ _ verify640
def rows650 : List Row := [(405982,19078), (407232,19082), (408484,19087), (409738,19091), (410994,19096), (412252,19100), (413512,19105), (414774,19109), (416037,19114), (417303,19118)]
theorem verify650 : walk 650 rows650 = true := by decide +kernel
theorem span650 : Span 650 660 := walk_sound _ _ verify650
def rows660 : List Row := [(418570,19123), (419840,19127), (421111,19132), (422384,19136), (423659,19141), (424936,19145), (426215,19150), (427496,19154), (428779,19158), (430064,19163)]
theorem verify660 : walk 660 rows660 = true := by decide +kernel
theorem span660 : Span 660 670 := walk_sound _ _ verify660
def rows670 : List Row := [(431350,19167), (432639,19172), (433929,19176), (435222,19180), (436516,19185), (437812,19189), (439110,19194), (440411,19198), (441713,19202), (443017,19207)]
theorem verify670 : walk 670 rows670 = true := by decide +kernel
theorem span670 : Span 670 680 := walk_sound _ _ verify670
def rows680 : List Row := [(444322,19211), (445630,19215), (446940,19220), (448252,19224), (449565,19228), (450881,19233), (452198,19237), (453517,19241), (454839,19246), (456162,19250)]
theorem verify680 : walk 680 rows680 = true := by decide +kernel
theorem span680 : Span 680 690 := walk_sound _ _ verify680
def rows690 : List Row := [(457487,19254), (458814,19258), (460143,19263), (461474,19267), (462806,19271), (464141,19275), (465478,19280), (466816,19284), (468157,19288), (469499,19292)]
theorem verify690 : walk 690 rows690 = true := by decide +kernel
theorem span690 : Span 690 700 := walk_sound _ _ verify690
theorem batch400 : Span 500 700 := merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (merge (span500) span510) span520) span530) span540) span550) span560) span570) span580) span590) span600) span610) span620) span630) span640) span650) span660) span670) span680) span690
end FM06.Dyadic
