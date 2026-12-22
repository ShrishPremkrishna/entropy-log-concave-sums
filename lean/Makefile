# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j2 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
MODULES := $(patsubst CarryBits/%.lean,%,$(wildcard CarryBits/*.lean))
o = $(patsubst %,$(OUT)/CarryBits/%.olean,$(1))

all: $(call o,$(MODULES))
$(OUT)/CarryBits/%.olean: CarryBits/%.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(OUT)/CarryBits
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"
$(call o,Sections): $(call o,Sign)
$(call o,Bridge): $(call o,Statement Bits)
$(call o,Roots): $(call o,Sections Bits)
$(call o,Binary): $(call o,Bits)
$(call o,Limit): $(call o,Roots)
$(call o,Extremal): $(call o,Limit)
$(call o,Entropy): $(call o,Statement Binary Extremal)
$(call o,Main): $(call o,Bridge Entropy)
$(call o,Audit): $(call o,Main PolyMain)
$(call o,PolyStatement): $(call o,Statement)
$(call o,PolyMain): $(call o,PolyStatement Limit)
.PHONY: all
