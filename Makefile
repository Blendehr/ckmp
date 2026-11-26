CC ?= cc
CFLAGS ?= -O2 -pipe
CFLAGS += -std=c11 -Wall -Wextra -Wpedantic
LDFLAGS ?=
LDLIBS ?=
PREFIX ?= /usr/local
ARTIST_AWARE_LIST ?= 1

ifdef artist_aware_list
ARTIST_AWARE_LIST := $(artist_aware_list)
endif

ifneq ($(filter 0 false no off,$(ARTIST_AWARE_LIST)),)
CFLAGS += -DCKMP_ARTIST_AWARE_LIST=0
endif

all: ckmp

ckmp: ckmp.c
	$(CC) $(CFLAGS) -o $@ $< $(LDFLAGS) $(LDLIBS)

install: ckmp
	install -Dm755 ckmp "$(DESTDIR)$(PREFIX)/bin/ckmp"

uninstall:
	rm -f "$(DESTDIR)$(PREFIX)/bin/ckmp"

clean:
	rm -f ckmp

.PHONY: all install uninstall clean
